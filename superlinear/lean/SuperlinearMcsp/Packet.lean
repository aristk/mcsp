/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WordRead

/-!
# Table addresses for the evaluator in §9

Bits are least significant first. The low part of an address contains the control fields,
including the cached short data. The high part contains the consecutive stream fragments.
Their respective capacities add to exactly the address width, including odd values of H.
-/

namespace SuperlinearMcsp.Packet

open WordRead

/-- The low n bits of a word in stream order. -/
def digits : Nat → Nat → Bits
  | 0, _ => []
  | n + 1, x => x.testBit 0 :: digits n (x / 2)

@[simp] theorem digits_length (n x : Nat) : (digits n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [digits, ih]

theorem digits_encode (xs : Bits) : digits xs.length (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [List.length_cons, digits, encode]
    have hb : (b.toNat + 2 * encode xs).testBit 0 = b := by
      rw [Nat.testBit_zero]
      cases b <;> simp
    have hd : (b.toNat + 2 * encode xs) / 2 = encode xs := by
      cases b <;> simp <;> omega
    rw [hb, hd, ih]

theorem encode_digits {n x : Nat} (h : x < 2 ^ n) : encode (digits n x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at h
    simp [digits, encode, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    rw [digits, encode, ih (by omega), Nat.testBit_zero]
    by_cases hx : x % 2 = 1 <;> simp [hx] <;> omega

theorem encode_lt (xs : Bits) : encode xs < 2 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [List.length_cons, Nat.pow_succ, encode]
    have := b.toNat_le
    omega

/-- Joining two prepacked strings takes one shift and one bitwise OR. -/
theorem encode_append (xs ys : Bits) :
    encode (xs ++ ys) = (encode ys <<< xs.length) ||| encode xs := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt (encode_lt xs), Nat.shiftLeft_eq]
  induction xs with
  | nil => simp [encode]
  | cons b xs ih =>
    rw [List.cons_append, encode, ih, List.length_cons, Nat.pow_succ, encode,
      ← Nat.mul_assoc]
    omega

def pad (cap : Nat) (xs : Bits) : Bits := xs ++ List.replicate (cap - xs.length) false

theorem pad_length {cap : Nat} {xs : Bits} (h : xs.length ≤ cap) : (pad cap xs).length = cap := by
  simp only [pad, List.length_append, List.length_replicate]
  omega

@[simp] theorem encode_pad (cap : Nat) (xs : Bits) : encode (pad cap xs) = encode xs := by
  have zeros (n : Nat) : encode (List.replicate n false) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, encode, ih]
  rw [pad, encode_append, zeros, Nat.zero_shiftLeft, Nat.zero_or]

/-- Widths come from the control record. Zero-length fields retain their ordinal. -/
def unpack : List Nat → Bits → List Bits
  | [], _ => []
  | w :: ws, xs => xs.take w :: unpack ws (xs.drop w)

theorem unpack_flatten (fs : List Bits) (tail : Bits) :
    unpack (fs.map List.length) (fs.flatten ++ tail) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, unpack, List.take_left,
      List.drop_left, ih]

/-- A fixed control field precedes the reserved payload area. -/
def controlWidth (H : Nat) : Nat := H / 2 - H / 4

def request (H : Nat) (control : Bits) (fragments : List Bits) : Bits :=
  pad (controlWidth H) control ++ pad (H / 4) fragments.flatten

theorem request_length {H : Nat} {control : Bits} {fs : List Bits}
    (hc : control.length ≤ controlWidth H) (hp : fs.flatten.length ≤ H / 4) :
    (request H control fs).length = H / 2 := by
  rw [request, List.length_append, pad_length hc, pad_length hp, controlWidth]
  omega

theorem request_word {H : Nat} {control : Bits} (fs : List Bits)
    (hc : control.length ≤ controlWidth H) :
    encode (request H control fs) = (encode fs.flatten <<< controlWidth H) ||| encode control := by
  rw [request, encode_append, pad_length hc, encode_pad, encode_pad]

theorem recover_control {H : Nat} {control : Bits} (fs : List Bits)
    (hc : control.length ≤ controlWidth H) :
    (request H control fs).take (controlWidth H) = pad (controlWidth H) control := by
  exact List.take_left' (pad_length hc)

theorem recover_payload {H : Nat} {control : Bits} (fs : List Bits)
    (hc : control.length ≤ controlWidth H) :
    unpack (fs.map List.length) ((request H control fs).drop (controlWidth H)) = fs := by
  rw [request, List.drop_left' (pad_length hc)]
  exact unpack_flatten fs _

/-- One table entry per possible address. The operation interpreting the bits is fixed
when the table is prepared, independently of any later input values or guesses. -/
def compile {α : Type} (H : Nat) (answer : Bits → α) : List α :=
  List.ofFn (fun x : Fin (2 ^ (H / 2)) ↦ answer (digits (H / 2) x.val))

theorem compile_length {α : Type} (H : Nat) (answer : Bits → α) :
    (compile H answer).length = 2 ^ (H / 2) := List.length_ofFn

theorem lookup {α : Type} {H : Nat} {xs : Bits} (h : xs.length = H / 2)
    (answer : Bits → α) : (compile H answer)[encode xs]? = some (answer xs) := by
  have hx := encode_lt xs
  rw [h] at hx
  rw [compile, List.getElem?_ofFn, dite_eq_left hx]
  simp only [← h, digits_encode]

end SuperlinearMcsp.Packet
