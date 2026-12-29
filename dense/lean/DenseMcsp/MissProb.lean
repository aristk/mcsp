/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

set_option linter.unusedSectionVars false

/-!
# Missing a support with independent samples (§4.3, "Finishing the rank construction")

One independent uniform position per block misses a fixed set `S_i` in every block with
probability at most `exp(-∑ |S_i|/|G|)`.
-/

namespace DenseMcsp

open Finset

variable {G : Type} [Fintype G] [Nonempty G] [DecidableEq G] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem miss_card (S : κ → Finset G) :
    ((univ.filter fun ω : κ → G => ∀ i, ω i ∉ S i).card : ℝ) ≤
      Real.exp (-(∑ i, ((S i).card : ℝ) / Fintype.card G)) * (Fintype.card G : ℝ) ^ Fintype.card κ := by
  have h1 : (univ.filter fun ω : κ → G => ∀ i, ω i ∉ S i) =
      Fintype.piFinset fun i => (S i)ᶜ := by
    ext ω; simp [Fintype.mem_piFinset]
  rw [h1, Fintype.card_piFinset]
  push_cast
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hterm : ∀ i, (((S i)ᶜ.card : ℕ) : ℝ) ≤
      (Fintype.card G : ℝ) * Real.exp (-(((S i).card : ℝ) / Fintype.card G)) := by
    intro i
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
    have h := Real.add_one_le_exp (-(((S i).card : ℝ) / Fintype.card G))
    have : (Fintype.card G : ℝ) - (S i).card =
        (Fintype.card G : ℝ) * (-(((S i).card : ℝ) / Fintype.card G) + 1) := by
      field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h hG.le
  calc ∏ i, (((S i)ᶜ.card : ℕ) : ℝ)
      ≤ ∏ i : κ, ((Fintype.card G : ℝ) * Real.exp (-(((S i).card : ℝ) / Fintype.card G))) :=
        Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hterm i)
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
          ← Finset.sum_neg_distrib]
        ring

end DenseMcsp
