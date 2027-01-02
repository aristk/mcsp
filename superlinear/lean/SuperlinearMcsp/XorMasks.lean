/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.UnionCount
import Mathlib.Tactic.FinCases

/-!
# From cardinalities of unions to weights of XORs

The identities apply repeatedly to the same masks. The two sides of a
mask may have different supports. Both estimates hold for the entire
family once every three masks can be tested on a common sample.
-/

noncomputable section

namespace SuperlinearMcsp.Splice

open Finset
open scoped Classical

variable {A : Type*} [Fintype A] [DecidableEq A]

def support (x : Cube A) : Finset A := univ.filter (fun i ↦ x i ≠ 0)
def weight (x : Cube A) := (support x).card

omit [DecidableEq A] in
theorem weight_sum (x : Cube A) : weight x = ∑ i, if x i ≠ 0 then 1 else 0 :=
  card_filter _ _

theorem union_two (x y : Cube A) :
    (support x ∪ support y).card = ∑ i, if x i ≠ 0 ∨ y i ≠ 0 then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext i
  simp [support]

theorem union_three (x y z : Cube A) :
    (support x ∪ support y ∪ support z).card =
      ∑ i, if x i ≠ 0 ∨ y i ≠ 0 ∨ z i ≠ 0 then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext i
  simp [support]

private theorem at_two (x y : ZMod 2) :
    (if x + y ≠ 0 then 1 else 0) + (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) =
      2 * (if x ≠ 0 ∨ y ≠ 0 then 1 else 0) := by
  revert x y
  decide

private theorem at_three (x y z : ZMod 2) :
    (if x + y + z ≠ 0 then 1 else 0) +
      2 * ((if x ≠ 0 ∨ y ≠ 0 then 1 else 0) + (if x ≠ 0 ∨ z ≠ 0 then 1 else 0) +
        (if y ≠ 0 ∨ z ≠ 0 then 1 else 0)) =
    4 * (if x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 then 1 else 0) +
      (if x ≠ 0 then 1 else 0) + (if y ≠ 0 then 1 else 0) + (if z ≠ 0 then 1 else 0) := by
  revert x y z
  decide

theorem two (x y : Cube A) :
    weight (x + y) + weight x + weight y = 2 * (support x ∪ support y).card := by
  simp only [weight_sum, union_two, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ ↦ at_two _ _

theorem three (x y z : Cube A) :
    weight (x + y + z) + 2 * ((support x ∪ support y).card + (support x ∪ support z).card +
      (support y ∪ support z).card) =
      4 * (support x ∪ support y ∪ support z).card + weight x + weight y + weight z := by
  simp only [weight_sum, union_two, union_three, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ ↦ at_three _ _ _

def Close (a b k : ℕ) := b ≤ a + k ∧ a ≤ b + k

def Unions (M : Cube A → Cube A → Prop) (d : ℕ) :=
  ∀ x x' y y' z z', M x x' → M y y' → M z z' →
    Close (support x ∪ support y ∪ support z).card
      (support x' ∪ support y' ∪ support z').card (9 * d)

variable {M : Cube A → Cube A → Prop} {d : ℕ}
  {x x' y y' z z' : Cube A}

theorem Unions.one (hu : Unions M d) (hx : M x x') :
    Close (weight x) (weight x') (9 * d) := by
  simpa only [Finset.union_self, weight] using hu _ _ _ _ _ _ hx hx hx

theorem Unions.pair (hu : Unions M d) (hx : M x x') (hy : M y y') :
    Close (support x ∪ support y).card (support x' ∪ support y').card (9 * d) := by
  simpa only [Finset.union_self] using hu _ _ _ _ _ _ hx hx hy

theorem Unions.xor_two (hu : Unions M d) (hx : M x x') (hy : M y y') :
    Close (weight (x + y)) (weight (x' + y')) (256 * d) := by
  have hp := hu.pair hx hy
  have h₁ := hu.one hx
  have h₂ := hu.one hy
  have h := two x y
  have h' := two x' y'
  unfold Close at *
  omega

theorem Unions.xor_three (hu : Unions M d) (hx : M x x') (hy : M y y') (hz : M z z') :
    Close (weight (x + y + z)) (weight (x' + y' + z')) (256 * d) := by
  have ht := hu _ _ _ _ _ _ hx hy hz
  have hp := hu.pair hx hy
  have hq := hu.pair hx hz
  have hr := hu.pair hy hz
  have h₁ := hu.one hx
  have h₂ := hu.one hy
  have h₃ := hu.one hz
  have h := three x y z
  have h' := three x' y' z'
  unfold Close at *
  omega

end SuperlinearMcsp.Splice
