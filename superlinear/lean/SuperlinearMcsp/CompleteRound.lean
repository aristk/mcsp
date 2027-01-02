/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RoundEnd

/-!
# A compression round with its exact index, degree, width and energy budgets
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger
variable {H v : ℕ}

variable {J : ℕ}

def roundLoss (H J : ℕ) := multiplier H * splitLoss H + J

theorem roundLoss_nonneg (H J : ℕ) : 0 ≤ roundLoss H J :=
  add_nonneg (mul_nonneg (multiplier_nonneg H) (splitLoss_nonneg H)) (by positivity)

theorem round_energy (f : FirstScale.Fixed H) {a P : ℕ} (ha : a ≤ P)
    {b : ℝ} (hb : 0 ≤ b) :
    multiplier H * (Price.rho ^ rounds H * b + splitLoss H * (P:ℝ)^Price.beta) +
      (J:ℝ) * (a:ℝ)^Price.beta ≤ b / 4 + roundLoss H J * (P:ℝ)^Price.beta := by
  have hh : (a:ℝ)^Price.beta ≤ (P:ℝ)^Price.beta :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha) (by linarith [Price.parameters.1])
  have hj := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) J)
  unfold roundLoss
  linarith only [mul_le_mul_of_nonneg_right (gain f) hb, hj]

theorem round_count [Fintype V] (hp : p = g + FirstScale.consumed H) :
    Fintype.card (Group g (Group (span H) V)) * 2^bundle H = Fintype.card (Group p V) := by
  have hu : p = g + span H + bundle H := by rw [hp,Nat.add_assoc]; rfl
  rw [end_size,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    hu,pow_add _ (g + span H),Nat.mul_right_comm]

variable [Fintype V] [Fintype E] [CommSemiring R]

theorem one_round (f : FirstScale.Fixed H) (hR : Restores R H J)
    (A : Family R V E p (baseDegree H)) (h : p = g + FirstScale.consumed H) (hg : 0 < g)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol R v)
    {m : ℕ} {b : ℝ} (hb₀ : 0 ≤ b) (hm : A.Bound m) (hb : A.EnergyBound b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family R (Group (span H) V) F g (baseDegree H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ∧ B.positions * 2^bundle H = A.positions ∧
      B.Open ∧ B.Bound (D H ^ 33 * m + J) ∧
      B.EnergyBound (b / 4 + roundLoss H J * (A.positions:ℝ)^Price.beta) := by
  obtain ⟨F,fi,B,hB,hcB,hwB,heB⟩ := round_start f A h hg hv hv' protocol hm hb
  obtain ⟨K,ki,C,hC,hcC,hoC,hwC,heC⟩ := round_end hR B hg hwB heB
  have hu : p = g + span H + bundle H := by rw [h, Nat.add_assoc]; rfl
  have ha : B.positions ≤ A.positions := positions_le (by omega)
  refine ⟨_,_,C,hC.trans hB,hcC.le.trans hcB,round_count h,hoC,?_,
    fun i ↦ (heC i).trans (round_energy f ha hb₀)⟩
  rw [show (33:ℕ) = 32 + 1 from rfl, pow_succ, Nat.mul_assoc]
  exact hwC

end SuperlinearMcsp.RegularNetwork.Family
