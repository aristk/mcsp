/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Disagreements
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# From a common bit permutation to approximate commutation

Uniform testing gives the number of disagreements of the two permutations
from the average Hamming distance of their pullbacks.
-/

noncomputable section

namespace SuperlinearMcsp.Disagreements

open Finset
open scoped Classical

variable {X : Type*} [Fintype X]

theorem probe (f p : Equiv.Perm X) (s x y : Binary X) :
    dist (s ∘ (f ∘ p)) (s ∘ (p ∘ f)) ≤
      2 * dist s x + dist (x ∘ f) y + dist ((x ∘ p) ∘ f) (y ∘ p) := by
  have ha := triangle (s ∘ (f ∘ p)) (x ∘ (f ∘ p)) (s ∘ (p ∘ f))
  have hb := triangle (x ∘ (f ∘ p)) (y ∘ p) (s ∘ (p ∘ f))
  have hc := triangle (y ∘ p) (x ∘ (p ∘ f)) (s ∘ (p ∘ f))
  have hl : dist (s ∘ (f ∘ p)) (x ∘ (f ∘ p)) = dist s x := right_comp _ _ (p.trans f)
  have hr : dist (x ∘ (p ∘ f)) (s ∘ (p ∘ f)) = dist s x :=
    (right_comp _ _ (f.trans p)).trans (dist_symm x s)
  have hm : dist (x ∘ (f ∘ p)) (y ∘ p) = dist (x ∘ f) y := right_comp (x ∘ f) y p
  have hn : dist (y ∘ p) (x ∘ (p ∘ f)) = dist ((x ∘ p) ∘ f) (y ∘ p) := dist_symm _ _
  rw [hl] at ha
  rw [hm] at hb
  rw [hr, hn] at hc
  omega

variable [DecidableEq X]

theorem commute {δ : ℝ} (hd : 0 ≤ δ) (f p : Equiv.Perm X)
    (x y : Binary X → Binary X)
    (near : (∑ s, (dist s (x s) : ℝ)) ≤ Fintype.card (Binary X) * δ)
    (basic : ∀ s, (dist (x s ∘ f) (y s) : ℝ) ≤ 2 ^ 17 * δ)
    (shifted : ∀ s, (dist ((x s ∘ p) ∘ f) (y s ∘ p) : ℝ) ≤ 2 ^ 17 * δ) :
    (defect f p : ℝ) ≤ 2 ^ 20 * δ := by
  have h (s : Binary X) :
      (dist (s ∘ (f ∘ p)) (s ∘ (p ∘ f)) : ℝ) ≤
        2 * (dist s (x s) : ℝ) + 2 ^ 18 * δ := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (probe f p s (x s) (y s))
    push_cast at hh
    linarith [basic s, shifted s]
  have hsum := sum_le_sum (s := univ) (fun s _ ↦ h s)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  have random :
      2 * (∑ s : Binary X, (dist (s ∘ (f ∘ p)) (s ∘ (p ∘ f)) : ℝ)) =
        (Fintype.card (Binary X) : ℝ) * defect f p := by
    exact_mod_cast random_bits (f ∘ p) (p ∘ f)
  have hc : (0 : ℝ) < Fintype.card (Binary X) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_nonneg hc.le hd, hsum, random, near]

end SuperlinearMcsp.Disagreements
