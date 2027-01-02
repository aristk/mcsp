/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Disagreements between maps and between bit tests of maps

Two distinct coordinates of a uniformly random binary string disagree
half the time. Flipping one coordinate pairs the two kinds of outcomes.
-/

noncomputable section

namespace SuperlinearMcsp.Disagreements

open Finset
open scoped Classical

variable {X Y Z : Type*}

def bit (x y : Y) : ℕ := if x = y then 0 else 1

@[simp] theorem bit_self (x : Y) : bit x x = 0 := by simp [bit]

theorem bit_of_ne {x y : Y} (h : x ≠ y) : bit x y = 1 := ite_eq_right h

theorem bit_symm (x y : Y) : bit x y = bit y x := by simp [bit, eq_comm]

theorem bit_triangle (x y z : Y) : bit x z ≤ bit x y + bit y z := by
  by_cases h : x = y
  · simp [h]
  · rw [bit_of_ne h]
    unfold bit
    split_ifs <;> omega

theorem bit_apply (f : Y → Z) (x y : Y) : bit (f x) (f y) ≤ bit x y := by
  by_cases h : x = y
  · simp [h]
  · rw [bit_of_ne h]
    unfold bit
    split <;> omega

variable [Fintype X]

def dist (f g : X → Y) := ∑ x, bit (f x) (g x)

theorem dist_symm (f g : X → Y) : dist f g = dist g f :=
  sum_congr rfl fun _ _ ↦ bit_symm _ _

theorem triangle (f g h : X → Y) : dist f h ≤ dist f g + dist g h := by
  unfold dist
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ bit_triangle _ _ _

theorem left_comp (f g : X → Y) (h : Y → Z) : dist (h ∘ f) (h ∘ g) ≤ dist f g :=
  sum_le_sum fun i _ ↦ bit_apply h (f i) (g i)

theorem right_comp [Fintype Z] (f g : X → Y) (e : Z ≃ X) :
    dist (f ∘ e) (g ∘ e) = dist f g := Equiv.sum_comp e (fun x ↦ bit (f x) (g x))

theorem dist_prod [Fintype Y] (f g : X × Y → Z) :
    dist f g = ∑ x, dist (fun y ↦ f (x,y)) (fun y ↦ g (x,y)) :=
  Fintype.sum_prod_type _

def defect (f : X → X) (p : Equiv.Perm X) := dist (f ∘ p) (p ∘ f)

theorem perturb (f g : X → X) (p : Equiv.Perm X) :
    defect g p ≤ defect f p + 2 * dist f g := by
  have h₁ := triangle (g ∘ p) (f ∘ p) (p ∘ g)
  have h₂ := triangle (f ∘ p) (p ∘ f) (p ∘ g)
  rw [right_comp, dist_symm g f] at h₁
  have h₃ := left_comp f g p
  unfold defect
  omega

variable [DecidableEq X]

abbrev Binary (X : Type*) := X → ZMod 2

def toggle (i : X) (s : Binary X) : Binary X :=
  fun k ↦ if k = i then s k + 1 else s k

private theorem flip_twice (x : ZMod 2) : x + 1 + 1 = x := by revert x; decide

omit [Fintype X] in
theorem involutive (i : X) : Function.Involutive (toggle i) := by
  intro s
  funext k
  by_cases h : k = i <;> simp [h, toggle, flip_twice]

private theorem flip_bit (a b : ZMod 2) : bit a b + bit (a + 1) b = 1 := by
  by_cases h : a = b
  · rw [h, bit_self, zero_add, bit_of_ne]
    exact (by decide : ∀ b : ZMod 2, b + 1 ≠ b) b
  · have hh : ∀ a b : ZMod 2, a ≠ b → a + 1 = b := by decide
    rw [bit_of_ne h, hh a b h, bit_self, add_zero]

theorem coordinate (i j : X) :
    2 * (∑ s : Binary X, bit (s i) (s j)) = Fintype.card (Binary X) * bit i j := by
  by_cases h : i = j
  · simp [h]
  rw [bit_of_ne h, mul_one]
  let e := (involutive i).toPerm
  let v (s : Binary X) := bit (s i) (s j)
  change 2 * ∑ s, v s = _
  rw [two_mul]
  calc
    _ = ∑ s, (v s + v (e s)) := by rw [sum_add_distrib, Equiv.sum_comp e v]
    _ = ∑ _s : Binary X, 1 := by
      apply sum_congr rfl
      intro s _
      change bit (s i) (s j) + bit (toggle i s i) (toggle i s j) = 1
      simp [toggle, Ne.symm h, flip_bit]
    _ = _ := by simp

theorem random_bits (f g : X → X) :
    2 * (∑ s : Binary X, dist (s ∘ f) (s ∘ g)) = Fintype.card (Binary X) * dist f g := by
  unfold dist
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_congr rfl fun i _ ↦ coordinate (f i) (g i)

end SuperlinearMcsp.Disagreements
