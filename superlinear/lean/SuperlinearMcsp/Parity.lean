/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

/-!
# Finite sums over wires in characteristic two

The bit strings are enumerated by length. The two ports of a loop see exactly the
same assignment. A private sum is local to one position and hence independent of
the other factors.
-/

namespace SuperlinearMcsp.Parity

abbrev Tape := List Bool

/-- XOR over all assignments, including the unique empty assignment. -/
def sumBits : Nat → (Tape → Bool) → Bool
  | 0, f => f []
  | n + 1, f =>
    sumBits n (fun x ↦ f (false :: x)) ^^ sumBits n (fun x ↦ f (true :: x))

theorem sum_congr {f g : Tape → Bool} {n : Nat}
    (h : ∀ x, x.length = n → f x = g x) : sumBits n f = sumBits n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [sumBits, sumBits]
    congr 1
    · exact ih fun x hx ↦ h (false :: x) (by simp [hx])
    · exact ih fun x hx ↦ h (true :: x) (by simp [hx])

theorem sum_zero (n : Nat) : sumBits n (fun _ ↦ false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumBits, ih]

theorem sum_xor (n : Nat) (f g : Tape → Bool) :
    sumBits n (fun x ↦ f x ^^ g x) = (sumBits n f ^^ sumBits n g) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits]
    rw [ih (fun x ↦ f (false :: x)) (fun x ↦ g (false :: x)),
      ih (fun x ↦ f (true :: x)) (fun x ↦ g (true :: x))]
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) =
      ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

theorem sum_const_and (n : Nat) (c : Bool) (f : Tape → Bool) :
    sumBits n (fun x ↦ c && f x) = (c && sumBits n f) := by
  cases c <;> simp [sum_zero]

theorem sum_comm (n m : Nat) (f : Tape → Tape → Bool) :
    sumBits n (fun x ↦ sumBits m (f x)) =
      sumBits m (fun y ↦ sumBits n (fun x ↦ f x y)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumBits, sum_xor m, ih (fun x ↦ f (false :: x)), ih (fun x ↦ f (true :: x))]

/-- Cutting a list of guesses into consecutive fields is a bijection even when a
field is empty. The proof makes no assumption on the predicate on the guesses. -/
theorem sum_append (n m : Nat) (f : Tape → Bool) :
    sumBits (n + m) f = sumBits n (fun x ↦ sumBits m (fun y ↦ f (x ++ y))) := by
  induction n generalizing f with
  | zero => simp [sumBits]
  | succ n ih =>
    simp only [Nat.succ_add, sumBits]
    rw [ih (fun x ↦ f (false :: x)), ih (fun x ↦ f (true :: x))]
    rfl

theorem sum_join (n m : Nat) (f : Tape → Tape → Bool) :
    sumBits (n + m) (fun z ↦ f (z.take n) (z.drop n)) =
      sumBits n (fun x ↦ sumBits m (f x)) := by
  rw [sum_append]
  apply sum_congr
  intro x hx
  apply sum_congr
  intro y _
  rw [List.take_left' hx, List.drop_left' hx]

theorem unique_padding (m : Nat) (c : Bool) :
    sumBits m (fun y ↦ (y == List.replicate m false) && c) = c := by
  induction m with
  | zero => simp [sumBits]
  | succ m ih => simp [sumBits, List.replicate_succ, ih, sum_zero]

/-- Requiring all unused bits of a guessed word to be zero preserves path parity. -/
theorem padded_word (n m : Nat) (f : Tape → Bool) :
    sumBits (n + m) (fun z ↦ (z.drop n == List.replicate m false) && f (z.take n)) =
      sumBits n f := by
  rw [sum_join n m (fun x y ↦ (y == List.replicate m false) && f x)]
  simp only [unique_padding]

/-- An unused guessed bit is one internal wire with the unary factor 1 at each end. -/
theorem unused_guess (rest : Bool) :
    sumBits 1 (fun _ ↦ true && true && rest) = false := by
  cases rest <;> rfl

/-- A wire with identical endpoints can be included once among the private bits of
the incident position. Other positions see only the remaining shared assignment z. -/
theorem privatize_loop (shared width privateBits : Nat) (outside : Tape → Bool)
    (localFactor : Tape → Tape → Tape → Tape → Bool) :
    sumBits (shared + width) (fun s ↦
      outside (s.take shared) && sumBits privateBits (fun y ↦
        localFactor (s.take shared) (s.drop shared) (s.drop shared) y)) =
    sumBits shared (fun z ↦ outside z && sumBits (width + privateBits) (fun u ↦
      localFactor z (u.take width) (u.take width) (u.drop width))) := by
  rw [sum_join shared width (fun z x ↦
    outside z && sumBits privateBits (fun y ↦ localFactor z x x y))]
  apply sum_congr
  intro z _
  rw [sum_const_and, sum_join width privateBits (fun x y ↦ localFactor z x x y)]

/-- Moving a loop from the shared count to the private count costs no extra bits. -/
theorem loop_budget (shared width incident privateBits external limit : Nat)
    (h : incident + 2 * width + privateBits + external ≤ limit) :
    shared ≤ shared + width ∧ incident + (width + privateBits) + external ≤ limit := by
  omega

end SuperlinearMcsp.Parity
