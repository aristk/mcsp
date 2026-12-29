/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

set_option linter.unusedSectionVars false

/-!
# Weight of a random word with independent biased bits (§4.1, intersecting code)

If each of `N` independent coordinates is one with probability at least `3/8` then the weight is
below `w` with probability at most `2^w (13/16)^N`.
-/

namespace DenseMcsp

open Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {N : ℕ}

theorem weight_tail (X : Fin N → Ω → Prop) [∀ k ω, Decidable (X k ω)]
    (hX : ∀ k, (3 : ℝ) / 8 * Fintype.card Ω ≤ (univ.filter fun ω => X k ω).card) (w : ℕ) :
    ((univ.filter fun ω : Fin N → Ω => (univ.filter fun k => X k (ω k)).card < w).card : ℝ) ≤
      2 ^ w * (13 / 16 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N := by
  classical
  let f : Fin N → Ω → ℝ := fun k ω => if X k ω then 1 / 2 else 1
  have hprod : ∀ ω : Fin N → Ω, ∏ k, f k (ω k) = (1 / 2 : ℝ) ^ (univ.filter fun k => X k (ω k)).card := by
    intro ω
    simp only [f]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hsum : ∀ k, ∑ ω : Ω, f k ω ≤ 13 / 16 * Fintype.card Ω := by
    intro k
    have h1 : ∑ ω : Ω, f k ω = Fintype.card Ω - (univ.filter fun ω => X k ω).card / 2 := by
      simp only [f]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have h2 : ((univ.filter fun ω => ¬ X k ω).card : ℝ) =
          Fintype.card Ω - (univ.filter fun ω => X k ω).card := by
        have := Finset.card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun ω => X k ω)
        rw [Finset.card_univ] at this
        have h3 : (((univ.filter fun ω => X k ω).card + (univ.filter fun ω => ¬ X k ω).card : ℕ) : ℝ)
            = Fintype.card Ω := by exact_mod_cast this
        push_cast at h3; linarith
      rw [h2]; ring
    rw [h1]
    have := hX k
    linarith
  have hbad : ∀ ω : Fin N → Ω, (if (univ.filter fun k => X k (ω k)).card < w then (1 : ℝ) else 0) ≤
      2 ^ w * ∏ k, f k (ω k) := by
    intro ω
    rw [hprod]
    split_ifs with h
    · have h2 : (1 / 2 : ℝ) ^ w ≤ (1 / 2) ^ (univ.filter fun k => X k (ω k)).card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
      have h3 : (2 : ℝ) ^ w * (1 / 2) ^ w = 1 := by rw [← mul_pow]; norm_num
      calc (1 : ℝ) = 2 ^ w * (1 / 2) ^ w := h3.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    · positivity
  calc ((univ.filter fun ω : Fin N → Ω => (univ.filter fun k => X k (ω k)).card < w).card : ℝ)
      = ∑ ω : Fin N → Ω, if (univ.filter fun k => X k (ω k)).card < w then (1 : ℝ) else 0 := by
        rw [Finset.card_filter]; push_cast; rfl
    _ ≤ ∑ ω : Fin N → Ω, 2 ^ w * ∏ k, f k (ω k) := Finset.sum_le_sum fun ω _ => hbad ω
    _ = 2 ^ w * ∏ k, ∑ ω : Ω, f k ω := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]
        rfl
    _ ≤ 2 ^ w * ∏ _k : Fin N, (13 / 16 * (Fintype.card Ω : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun k _ => ?_) fun k _ => hsum k)
          (by positivity)
        exact Finset.sum_nonneg fun ω _ => by simp only [f]; split_ifs <;> norm_num
    _ = 2 ^ w * (13 / 16 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]; ring

/-- Independent positions all miss an event of probability at least `c`. -/
theorem none_tail (A : Fin N → Ω → Prop) [∀ k ω, Decidable (A k ω)] (c : ℝ)
    (hA : ∀ k, c * Fintype.card Ω ≤ (univ.filter fun ω => A k ω).card) :
    ((univ.filter fun ω : Fin N → Ω => ∀ k, ¬ A k (ω k)).card : ℝ) ≤
      (1 - c) ^ N * (Fintype.card Ω : ℝ) ^ N := by
  classical
  have h1 : (univ.filter fun ω : Fin N → Ω => ∀ k, ¬ A k (ω k)) =
      Fintype.piFinset fun k => univ.filter fun ω => ¬ A k ω := by
    ext ω; simp [Fintype.mem_piFinset]
  rw [h1, Fintype.card_piFinset]
  push_cast
  have hk : ∀ k, (((univ.filter fun ω => ¬ A k ω).card : ℕ) : ℝ) ≤ (1 - c) * Fintype.card Ω := by
    intro k
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun ω => A k ω)
    rw [Finset.card_univ] at this
    have h3 : (((univ.filter fun ω => A k ω).card + (univ.filter fun ω => ¬ A k ω).card : ℕ) : ℝ)
        = Fintype.card Ω := by exact_mod_cast this
    push_cast at h3
    have := hA k
    linarith
  calc ∏ k : Fin N, (((univ.filter fun ω => ¬ A k ω).card : ℕ) : ℝ)
      ≤ ∏ _k : Fin N, ((1 - c) * (Fintype.card Ω : ℝ)) :=
        Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => hk k
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]

end DenseMcsp
