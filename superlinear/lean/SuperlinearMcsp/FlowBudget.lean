/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.DualFlow
import SuperlinearMcsp.PermGraph
import SuperlinearMcsp.Price

/-!
# The cost of the balancing flow at the selected exponent
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Price

def conjugate : ℝ := 2 ^ 34 + 1

theorem powers : Powers conjugate beta := by
  constructor <;> norm_num [conjugate, beta, delta]

theorem coefficient :
    2 * (2 * conjugate * (1920 * conjugate)) ^ beta ≤ (2 : ℝ) ^ 92 := by
  have hb : 0 ≤ beta := le_trans zero_le_one powers.hb
  have hlo : (0 : ℝ) ≤ 2 * conjugate * (1920 * conjugate) := by
    unfold conjugate
    positivity
  have hhi : 2 * conjugate * (1920 * conjugate) ≤ (2 : ℝ) ^ 82 := by
    norm_num [conjugate]
  have hex : (82 : ℝ) * beta ≤ 91 := by norm_num [beta, delta]
  calc
    _ ≤ 2 * ((2 : ℝ) ^ 82) ^ beta :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlo hhi hb) (by norm_num)
    _ = 2 * (2 : ℝ) ^ ((82 : ℝ) * beta) := by
      rw [Real.rpow_mul (by norm_num)]
      norm_cast
    _ ≤ 2 * (2 : ℝ) ^ (91 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hex) (by norm_num)
    _ = _ := by norm_num

theorem balancing {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {τ : Fin 48 → Equiv.Perm V} (h : Spreads τ)
    (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ (f : Fin 48 × V → ℝ) (z : V → ℝ),
      (∀ i, divergence (permGraph τ) f i = a i - mean a) ∧
      (∀ j i, (0 < f (j, i) → z (τ j i) < z i) ∧
        (f (j, i) < 0 → z i < z (τ j i))) ∧
      (∑ e, |f e| ^ beta) ≤ (2 : ℝ) ^ 92 * (∑ i, a i ^ beta) := by
  obtain ⟨f, z, hf, hz, he⟩ := exists_flow (expands_of_perms h) powers ha
  exact ⟨f, z, hf, fun j i ↦ hz (j, i),
    he.trans (mul_le_mul_of_nonneg_right coefficient (volume_nonneg ha _))⟩

end SuperlinearMcsp.Flow
