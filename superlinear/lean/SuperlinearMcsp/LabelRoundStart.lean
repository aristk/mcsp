/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LabelGroupRounds
import SuperlinearMcsp.RoundStart

/-!
# Entering the restoration graph with a common bounded rule table
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d k m v b s l a T H J K : ℕ}

open Trigger

def startCharge (H : ℕ) := extra (FirstScale.initial H) (rounds H)

variable [Fintype V] [Fintype E]

theorem start_labeled (f : FirstScale.Fixed H) (A : Family (Inputs m) V E p (baseDegree H))
    (h : p = g + FirstScale.consumed H) (hg : 0 < g)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod m) v)
    {e : ℝ} (hl : A.Bound l) (hb : A.EnergyBound e) (hr : A.Labels s a T)
    (hw : D H * l < 2 ^ b) (ha : D H * a < 2 ^ b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family (Inputs m) V F (g + span H) (D H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ∧
      B.Bound (D H * l) ∧ B.EnergyBound (Price.rho ^ rounds H * e +
        splitLoss H * (A.positions:ℝ)^Price.beta) ∧
      B.Labels (D H * s + startCharge H * (b+1)) (D H * a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  have hu : p = g + span H + bundle H := by rw [h,Nat.add_assoc]; rfl
  have ht : 2 ≤ FirstScale.initial H := by unfold FirstScale.initial; omega
  have hw' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (bundle_le f)) hw
  have ha' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (bundle_le f)) ha
  obtain ⟨F,fi,B,hB,hcB,hwB,_,heB,hrB,htB⟩ :=
    many_labeled A (rounds H) hu (by omega) ht hv hv' P hl hb hr hw' ha'
  let k := 2^(span H - degreeBits (FirstScale.initial H) (rounds H))
  have hk : D H = 2^degreeBits (FirstScale.initial H) (rounds H) * k := by
    unfold k
    rw [← pow_add,Nat.add_sub_of_le (split_bits f),power_D]
  have hk' : 0 < k := Nat.two_pow_pos _
  let C := ParallelRules.expand B hk hk'
  refine ⟨_,_,C,(ParallelRules.unchanged B hk hk').trans hB,
    hcB.trans (Nat.mul_le_mul_left _ (bundle_le f)),?_,?_,?_,htB⟩
  · exact fun i j ↦ (ParallelRules.width B hk hk' hwB i j).trans
      (Nat.mul_le_mul_right _ (bundle_le f))
  · intro i
    rw [splitLoss,add_mul,← add_assoc]
    have hp : (B.positions:ℝ)^Price.beta ≤ (A.positions:ℝ)^Price.beta :=
      power_positions (by omega)
    exact (ParallelRules.power B hk hk' heB i).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity)))
  · exact (hrB.parallel hk hk').mono
      (Nat.add_le_add_right (Nat.mul_le_mul_right s (bundle_le f)) _)
      (Nat.mul_le_mul_right a (bundle_le f)) le_rfl

end SuperlinearMcsp.RegularNetwork.Family
