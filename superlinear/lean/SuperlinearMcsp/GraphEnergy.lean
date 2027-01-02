/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphPrice
import SuperlinearMcsp.AbsorbLoops

/-!
# Normalized energy of a repeated graph
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router GlobalPrice
open scoped Classical

variable {V E : Type} {p d D k : ℕ}

variable (S : Shape V E p d) [Fintype V] [Fintype E] (w : Width p E)

def energy (_S : Shape V E p d) (w : Width p E) : ℝ :=
  Paint.factor (Fintype.card (Group p V)) d * ∑ e, slotPower (w e)

theorem energy_nonneg : 0 ≤ S.energy w := by
  apply mul_nonneg (Paint.factor_nonneg _ _)
  exact Finset.sum_nonneg fun _ _ ↦ by unfold slotPower; positivity

theorem energy_mono (T : Shape V E p d) (u : Width p E) (hw : ∀ i, u i ≤ w i) :
    T.energy u ≤ S.energy w := by
  apply mul_le_mul_of_nonneg_left _ (Paint.factor_nonneg _ _)
  refine Finset.sum_le_sum (fun i _ ↦ Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (hw i)) ?_)
  linarith [Price.parameters.1]

theorem residual_energy (r : Word p) : (S.residual r).energy (S.remain w) ≤ S.energy w :=
  S.energy_mono w _ _ (S.remain_le w)

include S in
theorem field_count :
    Fintype.card (Word p × E) * 2 = Fintype.card (Group p V) * d := by
  rw [Fintype.card_prod,Fintype.card_prod,Nat.mul_assoc,S.size,Nat.mul_assoc]

include S in
theorem field_bound :
    Fintype.card (Word p × E) ≤ Fintype.card (Group p V) * d := by
  rw [← S.field_count];omega

theorem width_energy (m : ℕ) (hw : ∀ i, w i ≤ m) :
    let P := Fintype.card (Group p V)
    S.energy w ≤ (d:ℝ)^Price.beta * (P:ℝ)^Price.beta * (m:ℝ)^Price.beta := by
  dsimp only
  rw [← Paint.factor_count, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Paint.factor_nonneg _ _)
  have he : 0 ≤ Price.beta := by linarith [Price.parameters.1]
  calc
    _ ≤ ∑ _ : Word p × E, (m:ℝ)^Price.beta :=
      Finset.sum_le_sum (fun i _ ↦ Real.rpow_le_rpow (by positivity) (by exact_mod_cast hw i) he)
    _ = (Fintype.card (Word p × E):ℝ) * (m:ℝ)^Price.beta := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast S.field_bound) (by positivity)

end SuperlinearMcsp.RegularNetwork.Shape
