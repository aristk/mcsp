/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ScheduledCount
import SuperlinearMcsp.SelfApplication

/-!
# Replay of the fixed-size log and the exact complement count

Address 2^a is reserved for idle ticks. Extra slots use distinct higher
addresses. Initialization writes, ticks and unused slots can now be
assigned to blocks using only their indices, without knowing the number
of memory accesses on the branch.
-/

noncomputable section

namespace SuperlinearMcsp.ScheduledRam

open ChoiceTape Execution Memory BoundedRam Initialization LogBuffer WordRead
open scoped Classical

variable {σ : Type} {W H Q a n b t base : ℕ} {input : Bits}

def format (H Q a : ℕ) : Format :=
  { RamScale.format H Q a with base := 2^a+1 }

theorem room (hH : 4 ≤ H) (hQ : Q ≤ 2^H) (ha : 2*H ≤ a)
    (hi : input.length = Storage.capacity Q H) : Valid (format H Q a) input := by
  have hf := RamScale.fit hH hQ ha hi
  refine ⟨hf.bits,hf.slots,hf.inputBelow.trans (Nat.le_succ _),?_,hf.lengthFits⟩
  have he := RamScale.address hQ ha
  have hu : Q*(2^H / 2)*2 ≤ 2^a :=
    (Nat.mul_assoc Q (2^H/2) 2).le.trans
      ((Nat.mul_le_mul_left Q (Nat.div_mul_le_self _ _)).trans he)
  have := Nat.two_pow_pos a
  change 2^a+1+Q*(2^H / 2) ≤ 2^(a+1)
  rw [pow_succ]
  omega

theorem safe (hi : input.length ≤ base) (hb : 0 < b) : Safe base b (startMem input) := by
  constructor
  · simp [startMem,List.getD_eq_getElem?_getD,List.getElem?_eq_none hi]
  · intro i
    exact (Bool.toNat_le _).trans_lt (Nat.lt_of_le_of_lt hb Nat.lt_two_pow_self)

theorem bound (p : Code σ) (hp : InBounds p base b) (s : State σ) (u : Tape W (2^b) n) :
    Bounded (base+1) (walk base p n t s u).rows := by
  induction n generalizing s t with
  | zero => simp [Bounded,walk]
  | succ n ih =>
    rw [walk]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · have h := fits p hp s (u 0).1
      simp only [record]
      cases ho : select p s (u 0).1 <;> rw [ho] at h <;> simp only [addr,FitsOp] at * <;> omega
    · exact ih _ _ _ he

def full (f : Format) (input : Bits) (z : Log σ) :=
  records input z.rows f.base (spare f input z.rows)

theorem length {f : Format} (hf : Valid f input) {z : Log σ} (hz : z.rows.length = f.n) :
    (full f input z).length = f.capacity := by
  rw [full, Initialization.length, spare, hz]
  have := hf.slots
  omega

theorem full_fits {f : Format} (hf : Valid f input) {z : Log σ} (hr : InRange f z.rows) :
    ∀ e ∈ full f input z, Fits f.b e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · rcases List.mem_append.mp h with h | h
    · exact init_fits hf.bits (by have := hf.inputBelow; have := hf.endBelow; omega) e h
    · exact hr.fields e h
  · refine init_fits hf.bits ?_ _ h
    rw [List.length_replicate,spare]
    have := hf.endBelow
    omega

def replay (f : Format) (input : Bits) (z : Log σ) :=
  if adjacent zeros zeros (sortedLog (full f input z)) then (accepting z.final).toNat else 0

theorem replay_eq {f : Format} (hf : Valid f input) {z : Log σ}
    (ht : Timed 1 f.n z.rows) (hl : Bounded f.base z.rows) :
    replay f input z = score (startMem input) z := by
  have he : Chronological (full f input z) := padded_timed ht hf.inputBelow hl _
  have h := certificate_iff he (sortedLog_sorted he) (sortedLog_perm _).symm zeros
  have hc : consistent zeros (full f input z) ↔ consistent (startMem input) z.rows :=
    (padded_iff (m := zeros) (fun _ _ ↦ rfl)
      (Initialization.bounded hf.inputBelow hl) _).trans (prepended input z.rows)
  exact if_congr (h.trans hc) rfl rfl

abbrev Choices (H Q a : ℕ) := Tape (2^a) (2^(a+1)) (Q * 2^H / 8)

def trace (p : Code σ) (s : State σ) (u : Choices H Q a) :=
  walk (2^a) (clip a (a+1) p) (Q * 2^H / 8) 1 s u

theorem checked_fields (p : Code σ) (s : State σ) (u : Choices H Q a)
    (hf : Valid (format H Q a) input) :
    let f := format H Q a
    let z := trace p s u
    (full f input z).length = f.capacity ∧ Chronological (full f input z) ∧
    ∀ e ∈ full f input z, Fits f.b e := by
  have hl := bound (t := 1) _ (bounded a (a+1) p) s u
  refine ⟨length hf (walk_length ..), padded_timed (walk_timed ..) hf.inputBelow hl _,
    full_fits hf ⟨hl,?_⟩⟩
  have hn := hf.lengthFits
  simp only [format,RamScale.format] at hn
  exact walk_fit _ (bounded a (a+1) p) (by rw [pow_succ]; have := Nat.two_pow_pos a; omega)
    (by omega) s u

def count (p : Code σ) (s : State σ) (H Q a : ℕ) (input : Bits) :=
  ∑ u : Choices H Q a, replay (format H Q a) input (trace p s u)

theorem count_eq (p : Code σ) (s : State σ) (hH : 4 ≤ H) (hQ : Q ≤ 2^H) (ha : 2*H ≤ a)
    (hi : input.length = Storage.capacity Q H) :
    count p s H Q a input =
      runPaths (clip a (a+1) p) (2^a) (Q*2^H/8) s (startMem input) := by
  have hf := room hH hQ ha hi
  have hb : input.length ≤ 2^a := (RamScale.fit hH hQ ha hi).inputBelow
  refine Eq.trans ?_ (paths (Nat.two_pow_pos a) _ (bounded a (a+1) p) _ 1 s
    (safe hb (by omega)))
  unfold count tally
  apply Fintype.sum_congr
  intro u
  exact replay_eq hf (walk_timed ..) (bound _ (bounded a (a+1) p) s u)

theorem complement (p : Code σ) (s : State σ) {k : ℕ} (hH : 4 ≤ H) (hQ : Q ≤ 2^H)
    (hk : 2*H ≤ wordWidth k) (hi : input.length = Storage.capacity Q H) :
    count p (.halt true) H Q (wordWidth k) input + count p s H Q (wordWidth k) input =
      SelfApplication.checked p s H k Q input := by
  rw [count_eq p _ hH hQ hk hi, count_eq p _ hH hQ hk hi, runPaths]
  exact (RamScale.counted p s _ hH hQ hk hi).symm

end SuperlinearMcsp.ScheduledRam
