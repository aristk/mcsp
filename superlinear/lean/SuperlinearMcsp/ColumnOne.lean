/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnGroup
import SuperlinearMcsp.ColumnCharge
import SuperlinearMcsp.ExplicitStepProgram

/-!
# Grouping with the canonical local tag for every anchor
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open Family WordRead GraphPackets DegreeCodedRestore Trigger
open scoped Classical

variable {V E S X : Type} {p q g t n d m s v b y M l : ℕ} [Fintype V] [Fintype E]
  {R : Budget}

set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000 in
theorem grouping (A : Family (Inputs 2) V E p d) (u : q = g + t) (hd : 2^t = d)
    (P : PairProtocol (ZMod 2) v) (he : 2 ∣ d)
    (hp : A.Open) (h : p = q + samples n)
    (hs : 2^n = 2*d) (hd₀ : 4 ≤ d) (hv : 24 ≤ v) (hv' : v ≤ 131072)
    {e : ℝ} (hl : A.Bound l) (hb : A.EnergyBound e) (hr : Supported R A m s y M)
    (hw : l < 2 ^ b) (ha : y < 2 ^ b)
    (hg : R.high ≤ g) (hN : A.positions*d ≤ R.columns*2^R.high)
    (hB : groupFactor d * l ≤ R.width) :
    ∃ B : Family (Inputs 2) V (StepBase V E d) g (nextDegree d),
      B.value = A.value ∧ B.count ≤ A.count * groupFactor d ∧
      B.Bound (groupFactor d * l) ∧
      B.EnergyBound (Price.rho * e + addition d * (A.positions:ℝ)^Price.beta) ∧
      Supported R B (groupCost p q n d m)
        (LocalChart.bits (groupFactor d) d b s (programBits d b)) (groupFactor d*y) M ∧
      Extends B.Term B.positions A.Term A.positions := by
  let C := fun i ↦ Classical.choice ((A.graph i).exists_paint h hs (hp i))
  have hw' : ∀ i j, A.width i j < 2 ^ b := fun i j ↦ lt_of_le_of_lt (hl i j) hw
  let F := factors C u hd P hd₀ he hw'
  let B := A.grouped C u hd v he F
  refine ⟨B,?_,A.grouped_count C u hd v he F hs hd₀,A.grouped_width C u hd v he F hd₀ hv hl,
    A.grouped_energy C u hd v he F hd₀ hv hv' hb,?_,A.grouped_tape C u hd v he F hd₀ hs⟩
  · unfold value
    change (∑ z : A.Term × Decisions g d V, _) = _
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun i ↦
      ((C (A.which i)).deterministicProgram_eval u hd (A.width i) P hd₀ he (hw' i)
        (A.factors i)).symm
  · obtain ⟨S,si,z,X,c,hc,H⟩ := hr
    refine H.group C u hd P hd₀ he hw' hc ha hg hN hv ?_
    have h₁ : 2*mStar d ≤ groupFactor d :=
      (Nat.mul_le_mul_right _ (show 2 ≤ 4 by decide)).trans
        (Nat.le_mul_of_pos_right _ (by omega))
    exact fun i j ↦ (Nat.mul_le_mul h₁ (hl i j)).trans hB

theorem one (A : Family (Inputs 2) V E p (2^t)) (h : p = g + groupBits t)
    (hg : 0 < g) (ht : 2 ≤ t) (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod 2) v)
    {e : ℝ} (hl : A.Bound l) (hb : A.EnergyBound e) (hr : Supported R A m s y M)
    (hw : 2 ^ groupBits t * l < 2 ^ b) (ha : 2 ^ groupBits t * y < 2 ^ b)
    (hu : R.high ≤ g) (hN : A.positions*2^t ≤ R.columns*2^R.high)
    (hB : 2^b ≤ R.width) (hm : p ≤ m) :
    ∃ B : Family (Inputs 2) V (StepBase V E (2^t)) g (2^(3+4*t)),
      B.value = A.value ∧ B.count ≤ A.count * 2^groupBits t ∧
      B.Bound (2^groupBits t * l) ∧ B.Open ∧
      B.EnergyBound (Price.rho * e + addition (2^t) * (A.positions:ℝ)^Price.beta) ∧
      Supported R B (stepFactor t * m) (2^groupBits t*s + expense (2^t) 1 * (b+1))
        (2^groupBits t*y) M ∧
      Extends B.Term B.positions A.Term A.positions := by
  obtain ⟨r,hrr⟩ := mask_exists (by omega : 0 < p)
  obtain ⟨z,hz⟩ := mask_exists hg
  have he : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
  have hn : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hq : p = (g+t) + samples (t+1) := by unfold groupBits at h; unfold samples; omega
  have ht' : 2^(t+1) = 2 * 2^t := pow_succ' _ _
  have hw₀ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hw
  have ha₀ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) ha
  have hs := hr.absorb r (b := b) (fun i j ↦ lt_of_le_of_lt (hl i j) hw₀)
  obtain ⟨B,hB',hc,hwB,hb',hr',hterm⟩ := grouping (A.absorb r) (g := g) (t := t)
    rfl rfl P he (A.absorb_open hrr) hq ht' hn hv hv' (A.absorb_bound r hl)
    (A.absorb_energy r hb) hs hw₀ ha₀ hu hN (by rw [group_size];exact hw.le.trans hB)
  rw [← group_degree,← group_size]
  rw [← group_size] at hw
  refine ⟨B.absorb z,(B.absorb_value z).trans (hB'.trans (A.absorb_value r)),hc,
    B.absorb_bound z hwB,B.absorb_open hz,B.absorb_energy z hb',?_,hterm⟩
  exact (hr'.absorb z (b := b) (fun i j ↦ lt_of_le_of_lt (hwB i j) hw)).mono
    (one_budget h ht (by omega) hm) (step_charge _ _ _) le_rfl le_rfl

end SuperlinearMcsp.Column
