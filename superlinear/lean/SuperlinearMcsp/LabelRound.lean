/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LabelRoundStart
import SuperlinearMcsp.LabelRoundEnd

/-!
# One full round with an explicit additive charge for the rule table
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d k m v b s l a T H J K : ℕ}

open Trigger

def fixedCharge (H K : ℕ) := startCharge H + endCharge H K

variable [Fintype V] [Fintype E]

theorem round_labeled (f : FirstScale.Fixed H) (hR : CodedRestore m H J K)
    (A : Family (Inputs m) V E p (baseDegree H)) (h : p = g + FirstScale.consumed H)
    (hg : 0 < g) (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod m) v)
    {e : ℝ} (he : 0 ≤ e) (hl : A.Bound l) (hb : A.EnergyBound e) (hr : A.Labels s a T)
    (hw : D H ^ 33 * l + J < 2 ^ b) (ha : D H * a < 2 ^ b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family (Inputs m) (Group (span H) V) F g (baseDegree H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ∧ B.positions * 2^bundle H = A.positions ∧
      B.Open ∧ B.Bound (D H ^ 33 * l + J) ∧
      B.EnergyBound (e / 4 + roundLoss H J * (A.positions:ℝ)^Price.beta) ∧
      B.Labels (D H * s + fixedCharge H K * (b+1)) (D H * a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  have hw' : D H * l < 2 ^ b := lt_of_le_of_lt
    ((Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 33 ≠ 0) _)).trans
      (Nat.le_add_right _ _)) hw
  obtain ⟨F,fi,B,hB,hcB,hwB,heB,hrB,htB⟩ :=
    start_labeled f A h hg hv hv' P hl hb hr hw' ha
  have hD : D H ^ 33 * l = D H ^ 32 * (D H * l) := by
    rw [show (33:ℕ) = 32 + 1 from rfl,pow_succ,Nat.mul_assoc]
  rw [hD] at hw
  obtain ⟨M,mi,C,hC,hcC,hoC,hwC,heC,hrC,htC⟩ :=
    end_labeled hR B hg hwB heB hrB hw ha
  have hu : p = g + span H + bundle H := by rw [h,Nat.add_assoc]; rfl
  have hp : B.positions ≤ A.positions := positions_le (by omega)
  rw [hD,fixedCharge,Nat.add_mul (startCharge H),← Nat.add_assoc]
  exact ⟨_,_,C,hC.trans hB,hcC.le.trans hcB,round_count h,hoC,hwC,
    fun i ↦ (heC i).trans (round_energy f hp he),hrC,htC.trans htB⟩

end SuperlinearMcsp.RegularNetwork.Family
