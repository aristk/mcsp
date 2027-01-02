/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShiftLeg
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Realizing all ordered pairs with independent routing tests

The intermediate row, the first test's internal variables and the second
test's internal variables are summed independently. The same calculation
works over any commutative semiring.
-/

noncomputable section

namespace SuperlinearMcsp.ShiftLeg

open Router Finset
open scoped Classical

set_option synthInstance.maxSize 512

variable {a j H : ℕ} {R I : Type*} [CommSemiring R] [Fintype I]

def Exact (F : Instance H → I → R) :=
  ∀ s, (∑ i, F s i) = if check H (pack s) then 1 else 0

abbrev Aux (a j : ℕ) (I : Type*) := Row a j × I × I

def pair (h : 2 ^ j ≤ a + j) (F : Instance (a + j) → I → R)
    (m : Site a j) (x y : Row a j) (z : Aux a j I) :=
  F (instanceOf h m.1 x z.1) z.2.1 *
  F (instanceOf h (0, m.2) (exchange z.1) (exchange y)) z.2.2

variable {F : Instance (a + j) → I → R}

theorem shift_test (h : 2 ^ j ≤ a + j) (hf : Exact F)
    (m : Site a j) (x y : Row a j) :
    (∑ z, pair h F m x y z) = if moved m x = y then 1 else 0 := by
  unfold Exact at hf
  simp only [Fintype.sum_prod_type, pair, ← mul_sum, ← sum_mul, hf]
  have first (z : Row a j) :
      check (a + j) (pack (instanceOf h m.1 x z)) = true ↔ permute m.1 x = z :=
    test_iff h m.1 x z
  simp only [first, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  exact if_congr (second h m x y) rfl rfl

abbrev Traffic (a j : ℕ) := Site a j → Site a j → Bool

def send (x : Traffic a j) (m : Site a j) : Row a j := fun i ↦ x i (shift i m)

def receive (y : Traffic a j) (m : Site a j) : Row a j := fun i ↦ y (shift i m) i

theorem all_shifts (x y : Traffic a j) :
    (∀ m, moved m (send x m) = receive y m) ↔ x = y := by
  constructor
  · intro hm
    funext i l
    obtain ⟨m, h, _⟩ := unique_mask l i
    rw [← h]
    simpa [moved, send, receive] using congrFun (hm m) l
  · rintro rfl m
    funext l
    simp [moved, send, receive]

def leg (h : 2 ^ j ≤ a + j) (F : Instance (a + j) → I → R) (x y : Traffic a j)
    (z : Site a j → Aux a j I) :=
  ∏ m, pair h F m (send x m) (receive y m) (z m)

theorem one_per_pair (h : 2 ^ j ≤ a + j) (hf : Exact F) (x y : Traffic a j) :
    (∑ z, leg h F x y z) = if x = y then 1 else 0 := by
  unfold leg
  rw [← Fintype.prod_sum (fun m ↦ pair h F m (send x m) (receive y m))]
  simp only [shift_test h hf, Fintype.prod_boole, all_shifts]

/-- Every repeated uniform leg introduces a fresh set of private assignments.
The zero-width case is included. -/
theorem uniform (h : 2 ^ j ≤ a + j) (hf : Exact F) {n : ℕ}
    (x y : Fin n → Traffic a j) :
    (∑ z : Fin n → Site a j → Aux a j I, ∏ i, leg h F (x i) (y i) (z i)) =
      if x = y then 1 else 0 := by
  rw [← Fintype.prod_sum (fun i ↦ leg h F (x i) (y i))]
  simp only [one_per_pair h hf, Fintype.prod_boole, ← funext_iff]

end SuperlinearMcsp.ShiftLeg
