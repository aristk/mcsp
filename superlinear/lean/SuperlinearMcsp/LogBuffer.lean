/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ChoiceTape
import SuperlinearMcsp.Control

/-!
# Fixed-length memory certificates

The chronological part has a length field and a zero tail. The sorted part has
a public length, including initialization writes and dummy records. All values
are encoded in little-endian order. The check compares a candidate with its
canonical re-encoding so that even unused bits are forced.
-/

namespace SuperlinearMcsp.LogBuffer

open Execution Memory Initialization WordRead Packet

def row (b : Nat) (e : Access) : Bits :=
  digits b e.addr ++ (digits b e.time ++ (digits b e.before ++ digits b e.after))

def parse (b : Nat) (xs : Bits) : Access :=
  let rest := xs.drop b
  let values := rest.drop b
  ⟨encode (xs.take b), encode (rest.take b), encode (values.take b), encode (values.drop b)⟩

def Fits (b : Nat) (e : Access) :=
  e.addr < 2 ^ b ∧ e.time < 2 ^ b ∧ e.before < 2 ^ b ∧ e.after < 2 ^ b

theorem row_size (b : Nat) (e : Access) : (row b e).length = 4 * b := by
  simp only [row, List.length_append, digits_length]
  omega

theorem parse_row {b : Nat} {e : Access} (h : Fits b e) : parse b (row b e) = e := by
  simp only [parse, row, List.take_left' (digits_length ..), List.drop_left' (digits_length ..),
    encode_digits h.1, encode_digits h.2.1, encode_digits h.2.2.1, encode_digits h.2.2.2]

def data (b : Nat) (xs : List Access) := (xs.map (row b)).flatten

def readList (b n : Nat) (xs : Bits) :=
  (unpack (List.replicate n (4 * b)) xs).map (parse b)

theorem data_length (b : Nat) (xs : List Access) :
    (data b xs).length = xs.length * (4 * b) :=
  Control.rows_length rfl fun _ _ ↦ row_size ..

theorem read_data {b : Nat} {xs : List Access} (h : ∀ e ∈ xs, Fits b e) (tail : Bits) :
    readList b xs.length (data b xs ++ tail) = xs :=
  Control.rows_decode rfl (fun _ _ ↦ row_size ..) (fun e he ↦ parse_row (h e he)) tail

structure Format where
  b : Nat
  base : Nat
  n : Nat
  capacity : Nat

def Format.width (f : Format) := f.b + (f.n * (4 * f.b) + f.capacity * (4 * f.b))

def encodeLog (f : Format) (xs ys : List Access) :=
  digits f.b xs.length ++ (pad (f.n * (4 * f.b)) (data f.b xs) ++ data f.b ys)

def decode (f : Format) (u : Bits) :=
  let n := encode (u.take f.b)
  let rest := u.drop f.b
  (readList f.b n rest, readList f.b f.capacity (rest.drop (f.n * (4 * f.b))))

variable {f : Format} {xs ys : List Access} {input : Bits}

structure Valid (f : Format) (input : Bits) : Prop where
  bits : 0 < f.b
  slots : input.length + f.n ≤ f.capacity
  inputBelow : input.length ≤ f.base
  endBelow : f.base + f.capacity ≤ 2 ^ f.b
  lengthFits : f.n < 2 ^ f.b

structure InRange (f : Format) (xs : List Access) : Prop where
  bounded : Bounded f.base xs
  fields : ∀ e ∈ xs, Fits f.b e

theorem encoded_length (hn : xs.length ≤ f.n) (hy : ys.length = f.capacity) :
    (encodeLog f xs ys).length = f.width := by
  have hr : (data f.b xs).length ≤ f.n * (4 * f.b) := by
    rw [data_length]
    exact Nat.mul_le_mul_right _ hn
  rw [encodeLog, List.length_append, List.length_append, digits_length, pad_length hr,
    data_length, hy]
  rfl

theorem decode_log (hf : Valid f input) (hn : xs.length ≤ f.n) (hx : InRange f xs)
    (hy : ys.length = f.capacity) (hg : ∀ e ∈ ys, Fits f.b e) :
    decode f (encodeLog f xs ys) = (xs, ys) := by
  have hr : (data f.b xs).length ≤ f.n * (4 * f.b) := by
    rw [data_length]
    exact Nat.mul_le_mul_right _ hn
  have hu : readList f.b f.capacity (data f.b ys) = ys := by
    simpa only [hy, List.append_nil] using read_data hg []
  unfold decode encodeLog
  simp only [List.take_left' (digits_length ..), List.drop_left' (digits_length ..),
    List.drop_left' (pad_length hr), encode_digits (Nat.lt_of_le_of_lt hn hf.lengthFits), hu]
  rw [pad, List.append_assoc, read_data hx.fields]

def spare (f : Format) (input : Bits) (xs : List Access) :=
  f.capacity - (input.length + xs.length)

def ordered (f : Format) (input : Bits) (xs : List Access) :=
  sortedLog (real input xs) ++ dummy f.base (spare f input xs)

theorem ordered_length (hf : Valid f input) (hn : xs.length ≤ f.n) :
    (ordered f input xs).length = f.capacity := by
  rw [ordered, List.length_append, (sortedLog_perm _).length_eq, real, List.length_append,
    init_length, dummy, init_length, List.length_replicate, spare]
  have := hf.slots
  omega

theorem init_fits {b start : Nat} {bs : Bits} (hp : 0 < b)
    (h : start + bs.length ≤ 2 ^ b) : ∀ e ∈ init start bs, Fits b e := by
  intro e he
  have ha := init_entry he
  have hb : e.before = 0 ∧ e.after ≤ 1 := by
    clear h ha
    induction bs generalizing start with
    | nil => simp [init] at he
    | cons u us ih =>
      rw [init, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨rfl, u.toNat_le⟩
      · exact ih he
  have := Nat.lt_of_le_of_lt hp Nat.lt_two_pow_self
  unfold Fits
  omega

theorem ordered_fits (hf : Valid f input) (hx : InRange f xs) :
    ∀ e ∈ ordered f input xs, Fits f.b e := by
  intro e he
  have := hf.endBelow
  have := hf.inputBelow
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp ((sortedLog_perm _).mem_iff.mp he) with h | h
    · exact init_fits hf.bits (by omega) _ h
    · exact hx.fields e h
  · refine init_fits hf.bits ?_ _ he
    rw [List.length_replicate, spare]
    omega

variable {σ : Type}

/-- Check the decoded slots and enforce the canonical padding. -/
def Accepts (f : Format) (p : Program σ) (s : State σ) (input u : Bits) : Prop :=
  let (xs, ys) := decode f u
  u = encodeLog f xs ys ∧ InRange f xs ∧
    localCheck p f.n 1 s xs true ∧
    Certificate zeros (records input xs f.base (spare f input xs)) ys

def witness (f : Format) (input : Bits) (r : Result) :=
  encodeLog f r.accesses (ordered f input r.accesses)

theorem exact_log (p : Program σ) (s : State σ) (hf : Valid f input)
    (hr : InRange f (execute p f.n 1 s (startMem input)).accesses) (u : Bits) :
    Accepts f p s input u ↔ u = witness f input (execute p f.n 1 s (startMem input)) ∧
      (execute p f.n 1 s (startMem input)).accept = true := by
  generalize he : execute p f.n 1 s (startMem input) = r at *
  obtain ⟨xs, answer⟩ := r
  change InRange f xs at hr
  have ht := local_timed ((replay_iff ..).mpr he.symm).1
  constructor
  · intro h
    unfold Accepts at h
    generalize decode f u = pair at h
    obtain ⟨as, bs⟩ := pair
    obtain ⟨hu, ha, hc⟩ := h
    obtain ⟨hx, hy⟩ := (Initialization.verified p s true hf.inputBelow ha.bounded _ _).mp hc
    rw [he, Result.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨hu.trans (congrArg (encodeLog f as) hy), rfl⟩
  · rintro ⟨rfl, ha⟩
    change answer = true at ha
    subst answer
    have hg := decode_log hf ht.slots hr (ordered_length hf ht.slots) (ordered_fits hf hr)
    simp only [Accepts, witness, hg]
    exact ⟨trivial, hr, (Initialization.verified p s true hf.inputBelow hr.bounded _ _).mpr
      ⟨he.symm, rfl⟩⟩

end SuperlinearMcsp.LogBuffer
