/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphEnergy
import SuperlinearMcsp.ParallelSlots

/-!
# Energy after filling the degree with parallel slots

The leading coefficients cancel exactly. Integer rounding costs at
most the number of new fields before multiplying by the normalization.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router SlotPrice GlobalPrice Paint
open scoped Classical

variable {V E : Type} {p d D k : ℕ}

theorem split_factor (P : ℕ) (hk : D = d*k) (h : 0 < k) :
    factor P D * (k:ℝ)^(1 - Price.beta) = factor P d := by
  have hp : (0:ℝ) < k := by exact_mod_cast h
  unfold factor
  rw [hk,Nat.cast_mul,← mul_assoc,Real.mul_rpow (by positivity) hp.le,
    mul_assoc,← Real.rpow_add hp,sub_add_sub_cancel,sub_self,Real.rpow_zero,mul_one]

variable (S : Shape V E p d) (hk : D = d*k) (w : Width p E)

theorem split_total [Fintype E] (h : 0 < k) :
    (∑ e, slotPower (parallelWidth w k e)) ≤
      (k:ℝ)^(1 - Price.beta) * (∑ e, slotPower (w e)) +
      (Fintype.card (Word p × E):ℝ) * k := by
  calc
    _ = ∑ e : Word p × E, splitPower (w e) k := by
      rw [← Equiv.sum_comp (Equiv.prodAssoc (Word p) E (Fin k)),Fintype.sum_prod_type]
      rfl
    _ ≤ ∑ e, ((k:ℝ)^(1 - Price.beta) * slotPower (w e) + k) :=
      Finset.sum_le_sum (fun e _ ↦ splitPower_le_scaled (w e) k h)
    _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]

variable [Fintype V] [Fintype E]

theorem parallel_energy (h : 0 < k) :
    let P := Fintype.card (Group p V)
    (S.parallelGraph hk).energy (parallelWidth w k) ≤
      S.energy w + (D:ℝ)^Price.beta * (P:ℝ)^Price.beta := by
  dsimp only
  unfold energy
  refine (mul_le_mul_of_nonneg_left (split_total w h) (factor_nonneg _ D)).trans ?_
  rw [mul_add, ← mul_assoc, split_factor _ hk h, ← factor_count]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (factor_nonneg _ _)
  have he : Fintype.card (Word p × E)*k ≤ Fintype.card (Group p V)*D := by
    rw [hk,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ S.field_bound
  exact_mod_cast he

end SuperlinearMcsp.RegularNetwork.Shape
