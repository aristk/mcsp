/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Spectrum
import SuperlinearMcsp.Weighted

/-!
# A linear-size chain evaluating the interpolant

Each layer has two selector bits and one private witness. An inactive layer
allows just the all-zero assignment. At an active layer one may stop at b,
continue with coefficient -a, or continue with the result of one call to the
verifier. The resulting recurrence is b + (X - a) * rest.
-/

namespace SuperlinearMcsp.Verifier

open WordRead Spectrum Weighted

def count : ℕ → (Bits → Bool) → ℕ
  | 0, f => (f []).toNat
  | n + 1, f => count n (fun x ↦ f (false :: x)) + count n (fun x ↦ f (true :: x))

theorem count_le (n : ℕ) (f : Bits → Bool) : count n f ≤ 2 ^ n := by
  induction n generalizing f with
  | zero => exact (f []).toNat_le
  | succ n ih =>
    rw [count, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

variable {p : ℕ}

theorem count_cast (n : ℕ) (f : Bits → Bool) :
    sumPrivate n (fun x ↦ ((f x).toNat : ZMod p)) = (count n f : ZMod p) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [sumPrivate, count, Nat.cast_add, ih (fun x ↦ f (false :: x)),
      ih (fun x ↦ f (true :: x))]

theorem sum_add_slots (r m : ℕ) (g : Bits → Bits → ZMod p) :
    sumPrivate (r + m) (fun u ↦ g (u.take r) (u.drop r)) =
      sumPrivate r (fun x ↦ sumPrivate m (g x)) := by
  induction r generalizing g with
  | zero => simp [sumPrivate]
  | succ r ih =>
    rw [Nat.succ_add, sumPrivate, sumPrivate]
    simp only [List.take_succ_cons, List.drop_succ_cons]
    rw [ih (fun x y ↦ g (false :: x) y), ih (fun x y ↦ g (true :: x) y)]

theorem sum_mul_left (r : ℕ) (c : ZMod p) (g : Bits → ZMod p) :
    sumPrivate r (fun x ↦ c * g x) = c * sumPrivate r g := by
  induction r generalizing g with
  | zero => rfl
  | succ r ih =>
    rw [sumPrivate, sumPrivate, mul_add, ih (fun x ↦ g (false :: x)), ih (fun x ↦ g (true :: x))]

theorem sum_mul_right (r : ℕ) (g : Bits → ZMod p) (c : ZMod p) :
    sumPrivate r (fun x ↦ g x * c) = sumPrivate r g * c := by
  simp only [mul_comm _ c, sum_mul_left]

theorem sum_product (r m : ℕ) (f g : Bits → ZMod p) :
    sumPrivate (r + m) (fun u ↦ f (u.take r) * g (u.drop r)) =
      sumPrivate r f * sumPrivate m g := by
  rw [sum_add_slots r m (fun x y ↦ f x * g y)]
  simp only [sum_mul_left, sum_mul_right]

theorem sum_zero (r : ℕ) : sumPrivate r (fun _ ↦ (0 : ZMod p)) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [sumPrivate, ih]

def inactive (r : ℕ) (c : ZMod p) (x : Bits) :=
  if x = List.replicate r false then c else 0

theorem inactive_sum (r : ℕ) (c : ZMod p) : sumPrivate r (inactive r c) = c := by
  induction r with
  | zero => simp [sumPrivate, inactive]
  | succ r ih =>
    rw [sumPrivate]
    simp only [inactive, List.replicate_succ, List.cons.injEq, true_and, Bool.true_eq_false,
      false_and, ite_false, sum_zero, add_zero]
    exact ih

def layer (r : ℕ) (f : Bits → Bool) (a b : ZMod p)
    (active more call : Bool) : Bits → ZMod p :=
  match active, more, call with
  | false, false, false => inactive r 1
  | true, false, false => inactive r b
  | true, true, false => inactive r (-a)
  | true, true, true => fun x ↦ (f x).toNat
  | _, _, _ => fun _ ↦ 0

def test (r : ℕ) (f : Bits → Bool) : Formula (ZMod p) → Bool → Bits → ZMod p
  | .zero, active, _ => if active then 0 else 1
  | .node a b t, active, more :: call :: rest =>
    layer r f a b active more call (rest.take r) * test r f t (active && more) (rest.drop r)
  | .node _ _ _, _, _ => 0

def length (r : ℕ) (t : Formula (ZMod p)) := (r + 2) * t.calls

theorem length_node (r : ℕ) (a b : ZMod p) (t : Formula (ZMod p)) :
    length r (.node a b t) = (r + length r t) + 1 + 1 := by
  rw [length, Formula.calls, Nat.mul_add, Nat.mul_one, length]
  omega

variable [Fact p.Prime]

theorem test_correct (r : ℕ) (f : Bits → Bool) (t : Formula (ZMod p)) (active : Bool) :
    sumPrivate (length r t) (test r f t active) =
      if active then t.eval (count r f : ZMod p) else 1 := by
  induction t generalizing active with
  | zero => simp [length, Formula.calls, sumPrivate, test, Formula.eval]
  | node a b t ih =>
    rw [length_node, sumPrivate, sumPrivate, sumPrivate]
    simp only [test]
    rw [sum_product r _ (layer r f a b active false false),
      sum_product r _ (layer r f a b active false true),
      sum_product r _ (layer r f a b active true false),
      sum_product r _ (layer r f a b active true true)]
    cases active <;>
      simp only [Bool.false_and, Bool.true_and, layer, inactive_sum, sum_zero,
        count_cast, ih, Bool.false_eq_true, ite_false, ite_true, Formula.eval, mul_one,
        add_zero]
    rw [← add_mul, add_comm (-a), ← sub_eq_add_neg]

/-- Every sample is classified with exactly the same number of verifier
slots and a fixed number of selector and witness bits. -/
theorem classify {s : Samples} {t : Formula (ZMod p)} (ht : Represents s t)
    (r : ℕ) (f : Bits → Bool) :
    length r t = (r + 2) * s.size ∧
    (count r f ∈ s.yes → sumPrivate (length r t) (test r f t true) = 1) ∧
    (count r f ∈ s.no → sumPrivate (length r t) (test r f t true) = 0) := by
  rw [test_correct, ite_eq_left rfl]
  exact ⟨congrArg (fun x ↦ (r + 2) * x) ht.1, ht.2.1 _, ht.2.2 _⟩

end SuperlinearMcsp.Verifier
