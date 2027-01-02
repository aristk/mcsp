/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnMany

/-!
# Restoring degree without losing the source bound
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open Family WordRead GraphPackets DegreeCodedRestore Trigger
open scoped Classical

variable {V E F S X : Type} {p q g t n d m s v b y M l a T r H J : ℕ}
  [Fintype V] [Fintype E] {R : Budget}

theorem start (f : FirstScale.Fixed H) (A : Family (Inputs 2) V E p (baseDegree H))
    (h : p = g + FirstScale.consumed H) (hg : 0 < g)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod 2) v)
    {e : ℝ} (hl : A.Bound l) (hb : A.EnergyBound e) (hr : Supported R A m s a T)
    (hw : D H * l < 2 ^ b) (ha : D H * a < 2 ^ b)
    (hu' : R.high ≤ g) (hN : A.positions * baseDegree H ≤ R.columns*2^R.high)
    (hlimit : 2^b ≤ R.width) (hm : p ≤ m) :
    ∃ (F : Type) (_ : Fintype F) (B : Family (Inputs 2) V F (g + span H) (D H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ∧
      B.Bound (D H * l) ∧ B.EnergyBound (Price.rho ^ rounds H * e +
        splitLoss H * (A.positions:ℝ)^Price.beta) ∧
      Supported R B (inner (FirstScale.initial H) (rounds H) m + D H) (D H * s + startCharge H * (b+1)) (D H * a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  have hu : p = g + span H + bundle H := by rw [h,Nat.add_assoc]; rfl
  have ht : 2 ≤ FirstScale.initial H := by unfold FirstScale.initial; omega
  have hw' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (bundle_le f)) hw
  have ha' := lt_of_le_of_lt (Nat.mul_le_mul_right _ (bundle_le f)) ha
  obtain ⟨F,fi,B,hB,hcB,hwB,_,heB,hrB,htB⟩ :=
    many A (rounds H) hu (by omega) ht hv hv' P hl hb hr hw' ha' (by omega) hN hlimit hm
  let k := 2^(span H - degreeBits (FirstScale.initial H) (rounds H))
  have hk : D H = 2^degreeBits (FirstScale.initial H) (rounds H) * k := by
    unfold k
    rw [← pow_add,Nat.add_sub_of_le (split_bits f),power_D]
  have hk' : 0 < k := Nat.two_pow_pos _
  have hkD : k ≤ D H :=
    (Nat.le_mul_of_pos_left k (Nat.two_pow_pos _)).trans_eq hk.symm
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
  · exact (hrB.parallel hk hk').mono (Nat.add_le_add_left hkD _)
      (Nat.add_le_add_right (Nat.mul_le_mul_right s (bundle_le f)) _)
      (Nat.mul_le_mul_right a (bundle_le f)) le_rfl

theorem round (f : FirstScale.Fixed H) (hR : RestorationBudget H (routeAdditive f) J)
    (A : Family (Inputs 2) V E p (baseDegree H)) (h : p = g + FirstScale.consumed H)
    (hg : 0 < g) (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod 2) v)
    {e : ℝ} (he : 0 ≤ e) (hl : A.Bound l) (hb : A.EnergyBound e) (hr : Supported R A m s a T)
    (hw : D H ^ 33 * l + J < 2 ^ b) (ha : D H * a < 2 ^ b)
    (hu' : R.high ≤ g) (hN : A.positions * baseDegree H ≤ R.columns*2^R.high)
    (hlimit : 2^b ≤ R.width) (hm : p ≤ m) (hm' : reserve f ≤ m) :
    ∃ (F : Type) (_ : Fintype F) (B : Family (Inputs 2) (Group (span H) V) F g (baseDegree H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ∧ B.positions * 2^bundle H = A.positions ∧
      B.Open ∧ B.Bound (D H ^ 33 * l + J) ∧
      B.EnergyBound (e / 4 + roundLoss H J * (A.positions:ℝ)^Price.beta) ∧
      Supported R B (D H^128*m) (D H * s + fixedCharge H (restoreK H) * (b+1)) (D H * a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  have hw' : D H * l < 2 ^ b := lt_of_le_of_lt
    ((Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 33 ≠ 0) _)).trans
      (Nat.le_add_right _ _)) hw
  obtain ⟨F,fi,B,hB,hcB,hwB,heB,hrB,htB⟩ :=
    start f A h hg hv hv' P hl hb hr hw' ha hu' hN hlimit hm
  have hD : D H ^ 33 * l = D H ^ 32 * (D H * l) := by
    rw [show (33:ℕ) = 32 + 1 from rfl,pow_succ,Nat.mul_assoc]
  rw [hD] at hw
  obtain ⟨M,mi,C,hC,hcC,hoC,hwC,heC,hrC,htC⟩ :=
    ending f hR B hg hu' hwB heB hrB hw ha
  have hu : p = g + span H + bundle H := by rw [h,Nat.add_assoc]; rfl
  have hp : B.positions ≤ A.positions := positions_le (by omega)
  rw [hD,fixedCharge,Nat.add_mul (startCharge H),← Nat.add_assoc]
  exact ⟨_,_,C,hC.trans hB,hcC.le.trans hcB,round_count h,hoC,hwC,
    fun i ↦ (heC i).trans (round_energy f hp he),
    hrC.mono (round_budget f hm' le_rfl) le_rfl le_rfl le_rfl,htC.trans htB⟩

end SuperlinearMcsp.Column
