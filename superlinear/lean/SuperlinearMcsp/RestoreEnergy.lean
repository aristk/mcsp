/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RestoreWidth

/-!
# Energy after restoring the degree

The raw sum includes the bundled external slots once and the internal
matrix entries at both ends. The factor involving D cancels when the
energy is normalized, with the same constants even for an empty graph.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger
variable {H v : ℕ}

open Price GlobalPrice

structure RestorationBudget (H : ℕ) (M : ℝ) (J : ℕ) : Prop where
  width : M ≤ (J:ℝ)^beta
  power : M * (baseDegree H:ℝ)^(beta-1) ≤ J

theorem restoration_budget (H : ℕ) (M : ℝ) : ∃ J : ℕ, RestorationBudget H M J := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (max 1 M) (M * (baseDegree H:ℝ)^(beta-1)))
  obtain ⟨h,hp⟩ := max_le_iff.mp hJ.le
  obtain ⟨ho,hm⟩ := max_le_iff.mp h
  exact ⟨J,hm.trans (Real.self_le_rpow_of_one_le ho parameters.1.le),hp⟩

def rawMultiplier (H : ℕ) := (D H:ℝ)^(beta-1) * (1 + 2 * charge H)

theorem restore_factor (H P : ℕ) :
    Paint.factor P (baseDegree H) * rawMultiplier H = multiplier H * Paint.factor P (D H) := by
  unfold Paint.factor rawMultiplier multiplier restorationFactor
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem restore_extra {M : ℝ} {J : ℕ} (hj : RestorationBudget H M J) (P : ℕ) :
    Paint.factor P (baseDegree H) * (P*M) ≤ (J:ℝ) * (P:ℝ)^beta := by
  unfold Paint.factor
  rw [Real.mul_rpow (by positivity) (by positivity)]
  calc
    _ = (M * (baseDegree H:ℝ)^(beta-1)) * ((P:ℝ) * (P:ℝ)^(beta-1)) := by ring
    _ ≤ _ := by
      rw [Flow.product_power (by positivity : 0 ≤ (P:ℝ)) parameters.1.le]
      exact mul_le_mul_of_nonneg_right hj.power (by positivity)

theorem restore_energy {F : Type} [Fintype V] [Fintype E] [Fintype F]
    {M : ℝ} {J : ℕ} (hj : RestorationBudget H M J)
    (S : Shape V E (g + span H) (D H)) (T : Shape (Group (span H) V) F g (baseDegree H))
    {w : Width (g + span H) E} {u : Width g F}
    (hu : (∑ e, slotPower (u e)) ≤ rawMultiplier H * (∑ e, slotPower (w e)) +
      Fintype.card (Group (g + span H) V) * M) :
    T.energy u ≤ multiplier H * S.energy w +
      J * (Fintype.card (Group (g + span H) V):ℝ)^beta := by
  rw [Shape.energy,Shape.energy,end_size]
  refine (mul_le_mul_of_nonneg_left hu (Paint.factor_nonneg _ _)).trans ?_
  rw [mul_add,← mul_assoc,restore_factor,mul_assoc]
  exact add_le_add le_rfl (restore_extra hj _)

theorem raw_sum {ext aux old M : ℝ} (P : ℕ)
    (he : ext ≤ (D H:ℝ)^(beta-1) * old)
    (hi : aux ≤ charge H * (D H:ℝ)^(beta-1) * (2 * old) + P * M) :
    ext + aux ≤ rawMultiplier H * old + P * M := by
  unfold rawMultiplier
  linarith only [he,hi]

end SuperlinearMcsp.RegularNetwork.Family
