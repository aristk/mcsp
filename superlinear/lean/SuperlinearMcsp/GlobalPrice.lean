/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SuperlinearMcsp.SlotPrice

/-!
# One global placement for an entire term

The two integer placement totals are compared after flooring every output-slot
power. One placement is then used for every pair in the term.
-/

open scoped BigOperators

namespace SuperlinearMcsp.GlobalPrice

noncomputable section

def widthSum {ι : Type*} [Fintype ι] (u : ι → ℕ) : ℕ := ∑ i, u i

def slotPower (w : ℕ) : ℝ := (w : ℝ) ^ Price.beta

def roundedSplit (n k : ℕ) : ℝ :=
  ∑ i : Fin k, Energy.roundedPower (SlotPrice.balancedWidth n k i)

def pairStay (high : Bool) (d a b v : ℕ) : ℝ :=
  if high then SlotPrice.highStayActual d a b v else SlotPrice.lowStayActual d a b

def pairMove (high : Bool) (d a b v : ℕ) : ℝ :=
  if high then SlotPrice.highMoveActual d a b else SlotPrice.lowMoveActual d a b v

def pairStayRounded (high : Bool) (d a b v : ℕ) : ℝ :=
  if high then
    roundedSplit (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4)) +
      roundedSplit (b - min a b / v) (3 * (Energy.mStar d / 4)) +
      roundedSplit (24 * (min a b / v)) (Energy.mStar d / 2)
  else
    roundedSplit a (3 * (Energy.mStar d / 4)) +
      roundedSplit b (3 * (Energy.mStar d / 4)) +
      roundedSplit 0 (Energy.mStar d / 2)

def pairMoveRounded (high : Bool) (d a b v : ℕ) : ℝ :=
  if high then roundedSplit (a + b) (2 * Energy.mStar d)
  else roundedSplit (a + b - min a b / v) (2 * Energy.mStar d)

def pairOldCost (d : ℕ) (u v : Fin (Energy.mStar d) → ℕ) : ℝ :=
  (∑ i, slotPower (u i)) + ∑ i, slotPower (v i)

def monoCost {M : Type*} [Fintype M] (w : M → ℕ) : ℝ := ∑ i, slotPower (w i)

def diagonalCost {D : Type*} [Fintype D] (w : D → ℕ) : ℝ := ∑ i, slotPower (w i)

def roundedSlotCost {I : Type*} [Fintype I] (w : I → ℕ) : ℝ :=
  ∑ i, Energy.roundedPower (w i)

def pairOldTotal {K : Type*} [Fintype K] (d : ℕ)
    (u v : K → Fin (Energy.mStar d) → ℕ) : ℝ := ∑ k, pairOldCost d (u k) (v k)

def pairStayTotal {K : Type*} [Fintype K] (high : K → Bool) (d v : ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  ∑ k, pairStay (high k) d (widthSum (u k)) (widthSum (w k)) v

def pairMoveTotal {K : Type*} [Fintype K] (high : K → Bool) (d v : ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  ∑ k, pairMove (high k) d (widthSum (u k)) (widthSum (w k)) v

def pairStayRoundedTotal {K : Type*} [Fintype K] (high : K → Bool) (d v : ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  ∑ k, pairStayRounded (high k) d (widthSum (u k)) (widthSum (w k)) v

def pairMoveRoundedTotal {K : Type*} [Fintype K] (high : K → Bool) (d v : ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  ∑ k, pairMoveRounded (high k) d (widthSum (u k)) (widthSum (w k)) v

def stayRoundedTotal {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  roundedSlotCost mono + roundedSlotCost diag + pairStayRoundedTotal high d v u w

def moveRoundedTotal {K M : Type*} [Fintype K] [Fintype M]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  roundedSlotCost mono + pairMoveRoundedTotal high d v u w

def stayActualTotal {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  monoCost mono + diagonalCost diag + pairStayTotal high d v u w

def moveActualTotal {K M : Type*} [Fintype K] [Fintype M]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  monoCost mono + pairMoveTotal high d v u w

def chooseStay {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : Bool :=
  decide (stayRoundedTotal high d v mono diag u w ≤ moveRoundedTotal high d v mono u w)

def chosenActualTotal {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) : ℝ :=
  if chooseStay high d v mono diag u w then
    stayActualTotal high d v mono diag u w
  else moveActualTotal high d v mono u w

def placementRoundingError {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (d : ℕ) : ℝ :=
  (Fintype.card M : ℝ) + (Fintype.card D : ℝ) +
    (Fintype.card K : ℝ) * (2 * (Energy.mStar d : ℝ))

private theorem delta_nonneg : 0 ≤ Price.delta := by norm_num [Price.delta]

private theorem beta_ge_one : 1 ≤ Price.beta := Price.parameters.1.le

theorem roundedSplit_le (n k : ℕ) :
    roundedSplit n k ≤ SlotPrice.splitPower n k := by
  unfold roundedSplit SlotPrice.splitPower
  apply Finset.sum_le_sum
  intro i hi
  exact (Energy.roundedPower_bounds (SlotPrice.balancedWidth n k i)).2

set_option maxHeartbeats 2000000 in
theorem splitPower_le_roundedSplit_add (n k : ℕ) :
    SlotPrice.splitPower n k ≤ roundedSplit n k + k := by
  unfold roundedSplit SlotPrice.splitPower
  calc
    (∑ i : Fin k, (SlotPrice.balancedWidth n k i : ℝ) ^ Price.beta) ≤
        ∑ i : Fin k, (Energy.roundedPower (SlotPrice.balancedWidth n k i) + 1) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      linarith [(Energy.roundedPower_bounds (SlotPrice.balancedWidth n k i)).1]
    _ = (∑ i : Fin k, Energy.roundedPower (SlotPrice.balancedWidth n k i)) + k := by
      simp [Finset.sum_add_distrib]

private theorem pair_slot_count (d : ℕ) (hd : 2 ∣ d) :
    3 * (Energy.mStar d / 4) + 3 * (Energy.mStar d / 4) +
      Energy.mStar d / 2 = 2 * Energy.mStar d := by
  have h4 : 4 ∣ Energy.mStar d := by
    rcases hd with ⟨t, rfl⟩
    refine ⟨2 * t ^ 2, ?_⟩
    simp [Energy.mStar]
    ring
  have h2 : 2 ∣ Energy.mStar d := ⟨d ^ 2, by simp [Energy.mStar]⟩
  have h4' := Nat.mul_div_cancel' h4
  have h2' := Nat.mul_div_cancel' h2
  omega

theorem pair_stay_rounded_le (high : Bool) (d a b v : ℕ)
    (_hd : 2 ∣ d) : pairStayRounded high d a b v ≤ pairStay high d a b v := by
  cases high
  · change roundedSplit a (3 * (Energy.mStar d / 4)) +
      roundedSplit b (3 * (Energy.mStar d / 4)) + roundedSplit 0 (Energy.mStar d / 2) ≤ _
    have h₁ := roundedSplit_le a (3 * (Energy.mStar d / 4))
    have h₂ := roundedSplit_le b (3 * (Energy.mStar d / 4))
    have h₃ := roundedSplit_le 0 (Energy.mStar d / 2)
    exact add_le_add (add_le_add h₁ h₂) h₃
  · change roundedSplit (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4)) +
      roundedSplit (b - min a b / v) (3 * (Energy.mStar d / 4)) +
      roundedSplit (24 * (min a b / v)) (Energy.mStar d / 2) ≤ _
    have h₁ := roundedSplit_le (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4))
    have h₂ := roundedSplit_le (b - min a b / v) (3 * (Energy.mStar d / 4))
    have h₃ := roundedSplit_le (24 * (min a b / v)) (Energy.mStar d / 2)
    exact add_le_add (add_le_add h₁ h₂) h₃

theorem pair_le_rounded_add (high : Bool) (d a b v : ℕ)
    (hd : 2 ∣ d) : pairStay high d a b v ≤
      pairStayRounded high d a b v + 2 * (Energy.mStar d : ℝ) := by
  cases high
  · change SlotPrice.splitPower a (3 * (Energy.mStar d / 4)) +
      SlotPrice.splitPower b (3 * (Energy.mStar d / 4)) +
      SlotPrice.splitPower 0 (Energy.mStar d / 2) ≤
      roundedSplit a (3 * (Energy.mStar d / 4)) +
        roundedSplit b (3 * (Energy.mStar d / 4)) + roundedSplit 0 (Energy.mStar d / 2) +
        2 * (Energy.mStar d : ℝ)
    have h₁ := splitPower_le_roundedSplit_add a (3 * (Energy.mStar d / 4))
    have h₂ := splitPower_le_roundedSplit_add b (3 * (Energy.mStar d / 4))
    have h₃ := splitPower_le_roundedSplit_add 0 (Energy.mStar d / 2)
    have hc := pair_slot_count d hd
    have hcast : ((3 * (Energy.mStar d / 4) + 3 * (Energy.mStar d / 4) +
        Energy.mStar d / 2 : ℕ) : ℝ) = 2 * (Energy.mStar d : ℝ) := by exact_mod_cast hc
    norm_num [Nat.cast_mul] at h₁ h₂ h₃
    push_cast at hcast
    calc
      SlotPrice.splitPower a _ + SlotPrice.splitPower b _ + SlotPrice.splitPower 0 _ ≤
          (roundedSplit a (3 * (Energy.mStar d / 4)) + 3 * ↑(Energy.mStar d / 4)) +
            (roundedSplit b (3 * (Energy.mStar d / 4)) + 3 * ↑(Energy.mStar d / 4)) +
            (roundedSplit 0 (Energy.mStar d / 2) + ↑(Energy.mStar d / 2) ) := by linarith
      _ = roundedSplit a (3 * (Energy.mStar d / 4)) +
            roundedSplit b (3 * (Energy.mStar d / 4)) + roundedSplit 0 (Energy.mStar d / 2) +
            2 * (Energy.mStar d : ℝ) := by linarith [hcast]
  · change SlotPrice.splitPower (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4)) +
      SlotPrice.splitPower (b - min a b / v) (3 * (Energy.mStar d / 4)) +
      SlotPrice.splitPower (24 * (min a b / v)) (Energy.mStar d / 2) ≤
      roundedSplit (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4)) +
        roundedSplit (b - min a b / v) (3 * (Energy.mStar d / 4)) +
        roundedSplit (24 * (min a b / v)) (Energy.mStar d / 2) +
        2 * (Energy.mStar d : ℝ)
    have h₁ := splitPower_le_roundedSplit_add
      (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4))
    have h₂ := splitPower_le_roundedSplit_add (b - min a b / v)
      (3 * (Energy.mStar d / 4))
    have h₃ := splitPower_le_roundedSplit_add (24 * (min a b / v)) (Energy.mStar d / 2)
    have hc := pair_slot_count d hd
    have hcast : ((3 * (Energy.mStar d / 4) + 3 * (Energy.mStar d / 4) +
        Energy.mStar d / 2 : ℕ) : ℝ) = 2 * (Energy.mStar d : ℝ) := by exact_mod_cast hc
    norm_num [Nat.cast_mul] at h₁ h₂ h₃
    push_cast at hcast
    calc
      SlotPrice.splitPower (a - 24 * (min a b / v)) _ +
          SlotPrice.splitPower (b - min a b / v) _ +
          SlotPrice.splitPower (24 * (min a b / v)) _ ≤
          (roundedSplit (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4)) +
              3 * ↑(Energy.mStar d / 4)) +
            (roundedSplit (b - min a b / v) (3 * (Energy.mStar d / 4)) +
              3 * ↑(Energy.mStar d / 4)) +
            (roundedSplit (24 * (min a b / v)) (Energy.mStar d / 2) +
              ↑(Energy.mStar d / 2)) := by linarith
      _ = roundedSplit (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4)) +
            roundedSplit (b - min a b / v) (3 * (Energy.mStar d / 4)) +
            roundedSplit (24 * (min a b / v)) (Energy.mStar d / 2) +
            2 * (Energy.mStar d : ℝ) := by linarith [hcast]

theorem pair_move_rounded_le (high : Bool) (d a b v : ℕ) :
    pairMoveRounded high d a b v ≤ pairMove high d a b v := by
  cases high
  · change roundedSplit (a + b - min a b / v) (2 * Energy.mStar d) ≤ _
    exact roundedSplit_le _ _
  · change roundedSplit (a + b) (2 * Energy.mStar d) ≤ _
    exact roundedSplit_le _ _

theorem pair_move_le_rounded_add (high : Bool) (d a b v : ℕ) :
    pairMove high d a b v ≤ pairMoveRounded high d a b v +
      2 * (Energy.mStar d : ℝ) := by
  cases high
  · change SlotPrice.splitPower (a + b - min a b / v) (2 * Energy.mStar d) ≤
      roundedSplit (a + b - min a b / v) (2 * Energy.mStar d) +
        2 * (Energy.mStar d : ℝ)
    have h := splitPower_le_roundedSplit_add (a + b - min a b / v) (2 * Energy.mStar d)
    norm_num [Nat.cast_mul] at h
    exact h
  · change SlotPrice.splitPower (a + b) (2 * Energy.mStar d) ≤
      roundedSplit (a + b) (2 * Energy.mStar d) + 2 * (Energy.mStar d : ℝ)
    have h := splitPower_le_roundedSplit_add (a + b) (2 * Energy.mStar d)
    norm_num [Nat.cast_mul] at h
    exact h

theorem bundle_old_lower (d : ℕ) (hd : 0 < d)
    (u : Fin (Energy.mStar d) → ℕ) :
    Energy.bundleScale d * (widthSum u : ℝ) ^ Price.beta ≤
      ∑ i, slotPower (u i) := by
  let m : ℝ := Energy.mStar d
  have hm : 0 < m := by
    dsimp [m, Energy.mStar]
    positivity
  have hsum : (∑ i : Fin (Energy.mStar d), (u i : ℝ)) = (widthSum u : ℝ) := by
    simp [widthSum, Nat.cast_sum]
  have hweights : (∑ _i : Fin (Energy.mStar d), (1 / m : ℝ)) = 1 := by
    simp [m, Fintype.card_fin]
    exact div_self (ne_of_gt hm)
  have hj := (convexOn_rpow beta_ge_one).map_sum_le
    (t := (Finset.univ : Finset (Fin (Energy.mStar d))))
    (w := fun _ : Fin (Energy.mStar d) => (1 / m : ℝ))
    (p := fun i => (u i : ℝ))
    (by intro i hi; positivity)
    hweights
    (by intro i hi; simp)
  have hmeanL : (∑ i : Fin (Energy.mStar d), (1 / m : ℝ) * (u i : ℝ)) =
      (widthSum u : ℝ) / m := by
    rw [← Finset.mul_sum]
    rw [hsum]
    ring
  have hmeanR : (∑ i : Fin (Energy.mStar d), (1 / m : ℝ) * slotPower (u i)) =
      (∑ i, slotPower (u i)) / m := by
    rw [← Finset.mul_sum]
    ring
  have hj' : ((widthSum u : ℝ) / m) ^ Price.beta ≤
      (∑ i, slotPower (u i)) / m := by
    calc
      ((widthSum u : ℝ) / m) ^ Price.beta =
          (∑ i : Fin (Energy.mStar d), (1 / m : ℝ) * (u i : ℝ)) ^ Price.beta := by rw [hmeanL]
      _ ≤ ∑ i : Fin (Energy.mStar d), (1 / m : ℝ) * (u i : ℝ) ^ Price.beta := by
        simpa only [smul_eq_mul] using hj
      _ = (∑ i, slotPower (u i)) / m := by simpa [slotPower] using hmeanR
  have hmul := mul_le_mul_of_nonneg_left hj' hm.le
  have hdivpow : ((widthSum u : ℝ) / m) ^ Price.beta =
      (widthSum u : ℝ) ^ Price.beta / m ^ Price.beta :=
    Real.div_rpow (Nat.cast_nonneg _) hm.le Price.beta
  have hscale : m ^ (1 - Price.beta) = m / m ^ Price.beta := by
    simpa [Real.rpow_one] using Real.rpow_sub hm 1 Price.beta
  have hfinal : m * (((widthSum u : ℝ) ^ Price.beta) / m ^ Price.beta) =
      m ^ (1 - Price.beta) * (widthSum u : ℝ) ^ Price.beta := by
    rw [hscale]
    field_simp
  unfold Energy.bundleScale
  dsimp [m] at hmul hdivpow hfinal ⊢
  rw [hdivpow] at hmul
  rw [hfinal] at hmul
  calc
    (↑(Energy.mStar d)) ^ (1 - Price.beta) * (↑(widthSum u)) ^ Price.beta ≤
        (↑(Energy.mStar d)) * ((∑ i, slotPower (u i)) / (↑(Energy.mStar d))) := hmul
    _ = ∑ i, slotPower (u i) := by
      change m * ((∑ i, slotPower (u i)) / m) = _
      field_simp [ne_of_gt hm]

def pairAverageActual (high : Bool) (d a b v : ℕ) : ℝ :=
  (pairStay high d a b v + pairMove high d a b v) / 2

set_option maxRecDepth 8192 in
theorem pair_average_old_bound (high : Bool) (d v : ℕ)
    (u w : Fin (Energy.mStar d) → ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    pairAverageActual high d (widthSum u) (widthSum w) v ≤
      Price.xi * pairOldCost d u w +
        (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ)) := by
  have hu := bundle_old_lower d (by omega) u
  have hw := bundle_old_lower d (by omega) w
  have hOld : Energy.bundleScale d *
      ((widthSum u : ℝ) ^ Price.beta + (widthSum w : ℝ) ^ Price.beta) ≤
        pairOldCost d u w := by
    calc
      Energy.bundleScale d *
          ((widthSum u : ℝ) ^ Price.beta + (widthSum w : ℝ) ^ Price.beta) =
          Energy.bundleScale d * (widthSum u : ℝ) ^ Price.beta +
            Energy.bundleScale d * (widthSum w : ℝ) ^ Price.beta := by ring
      _ ≤ pairOldCost d u w := by
        unfold pairOldCost
        exact add_le_add hu hw
  have hAvg : pairAverageActual high d (widthSum u) (widthSum w) v ≤
      Energy.bundleScale d *
        (Price.xi * ((widthSum u : ℝ) ^ Price.beta + (widthSum w : ℝ) ^ Price.beta) +
          (2 : ℝ) ^ 60) + 2 * (Energy.mStar d : ℝ) := by
    cases high
    · change SlotPrice.lowAverageActual d (widthSum u) (widthSum w) v ≤ _
      exact SlotPrice.low_average_actual_bound d (widthSum u) (widthSum w) v hd heven hv hv'
    · change SlotPrice.highAverageActual d (widthSum u) (widthSum w) v ≤ _
      exact SlotPrice.high_average_actual_bound d (widthSum u) (widthSum w) v hd heven hv hv'
  have hXi : 0 ≤ Price.xi := by
    rcases Price.parameters.2.2.1 with h | h <;> linarith
  have hscaled := mul_le_mul_of_nonneg_left hOld hXi
  nlinarith [hAvg, hscaled]

theorem roundedCost_le {I : Type*} [Fintype I] (w : I → ℕ) :
    (∑ i, Energy.roundedPower (w i)) ≤ ∑ i, slotPower (w i) := by
  apply Finset.sum_le_sum
  intro i hi
  exact (Energy.roundedPower_bounds (w i)).2

theorem cost_le_rounded_add {I : Type*} [Fintype I] (w : I → ℕ) :
    (∑ i, slotPower (w i)) ≤ (∑ i, Energy.roundedPower (w i)) + Fintype.card I := by
  calc
    (∑ i, slotPower (w i)) ≤ ∑ i, (Energy.roundedPower (w i) + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (Energy.roundedPower_bounds (w i)).1
      dsimp [slotPower]
      linarith
    _ = (∑ i, Energy.roundedPower (w i)) + Fintype.card I := by
      rw [Finset.sum_add_distrib]
      simp

theorem pair_stay_rounded_total_le {K : Type*} [Fintype K]
    (high : K → Bool) (d v : ℕ) (u w : K → Fin (Energy.mStar d) → ℕ)
    (heven : 2 ∣ d) : pairStayRoundedTotal high d v u w ≤ pairStayTotal high d v u w := by
  unfold pairStayRoundedTotal pairStayTotal
  apply Finset.sum_le_sum
  intro k hk
  exact pair_stay_rounded_le (high k) d (widthSum (u k)) (widthSum (w k)) v heven

theorem pair_stay_total_le_rounded_add {K : Type*} [Fintype K]
    (high : K → Bool) (d v : ℕ) (u w : K → Fin (Energy.mStar d) → ℕ)
    (heven : 2 ∣ d) : pairStayTotal high d v u w ≤ pairStayRoundedTotal high d v u w +
      (Fintype.card K : ℝ) * (2 * (Energy.mStar d : ℝ)) := by
  unfold pairStayRoundedTotal pairStayTotal
  calc
    (∑ k, pairStay (high k) d (widthSum (u k)) (widthSum (w k)) v) ≤
        ∑ k, (pairStayRounded (high k) d (widthSum (u k)) (widthSum (w k)) v +
          2 * (Energy.mStar d : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact pair_le_rounded_add (high k) d (widthSum (u k)) (widthSum (w k)) v heven
    _ = pairStayRoundedTotal high d v u w +
        (Fintype.card K : ℝ) * (2 * (Energy.mStar d : ℝ)) := by
      calc
        (∑ k, (pairStayRounded (high k) d (widthSum (u k)) (widthSum (w k)) v +
            2 * (Energy.mStar d : ℝ))) =
            (∑ k, pairStayRounded (high k) d (widthSum (u k)) (widthSum (w k)) v) +
              ∑ _k : K, 2 * (Energy.mStar d : ℝ) := Finset.sum_add_distrib
        _ = pairStayRoundedTotal high d v u w +
            (Fintype.card K : ℝ) * (2 * (Energy.mStar d : ℝ)) := by
          simp [pairStayRoundedTotal]

theorem pair_move_rounded_total_le {K : Type*} [Fintype K]
    (high : K → Bool) (d v : ℕ) (u w : K → Fin (Energy.mStar d) → ℕ) :
    pairMoveRoundedTotal high d v u w ≤ pairMoveTotal high d v u w := by
  unfold pairMoveRoundedTotal pairMoveTotal
  apply Finset.sum_le_sum
  intro k hk
  exact pair_move_rounded_le (high k) d (widthSum (u k)) (widthSum (w k)) v

theorem pair_move_total_le_rounded_add {K : Type*} [Fintype K]
    (high : K → Bool) (d v : ℕ) (u w : K → Fin (Energy.mStar d) → ℕ) :
    pairMoveTotal high d v u w ≤ pairMoveRoundedTotal high d v u w +
      (Fintype.card K : ℝ) * (2 * (Energy.mStar d : ℝ)) := by
  unfold pairMoveRoundedTotal pairMoveTotal
  calc
    (∑ k, pairMove (high k) d (widthSum (u k)) (widthSum (w k)) v) ≤
        ∑ k, (pairMoveRounded (high k) d (widthSum (u k)) (widthSum (w k)) v +
          2 * (Energy.mStar d : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      exact pair_move_le_rounded_add (high k) d (widthSum (u k)) (widthSum (w k)) v
    _ = pairMoveRoundedTotal high d v u w +
        (Fintype.card K : ℝ) * (2 * (Energy.mStar d : ℝ)) := by
      calc
        (∑ k, (pairMoveRounded (high k) d (widthSum (u k)) (widthSum (w k)) v +
            2 * (Energy.mStar d : ℝ))) =
            (∑ k, pairMoveRounded (high k) d (widthSum (u k)) (widthSum (w k)) v) +
              ∑ _k : K, 2 * (Energy.mStar d : ℝ) := Finset.sum_add_distrib
        _ = pairMoveRoundedTotal high d v u w +
            (Fintype.card K : ℝ) * (2 * (Energy.mStar d : ℝ)) := by
          simp [pairMoveRoundedTotal]

theorem stay_rounded_le_actual {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) (heven : 2 ∣ d) :
    stayRoundedTotal high d v mono diag u w ≤ stayActualTotal high d v mono diag u w := by
  unfold stayRoundedTotal stayActualTotal monoCost diagonalCost roundedSlotCost
  exact add_le_add (add_le_add (roundedCost_le mono) (roundedCost_le diag))
    (pair_stay_rounded_total_le high d v u w heven)

theorem move_rounded_le_actual {K M : Type*} [Fintype K] [Fintype M]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) :
    moveRoundedTotal high d v mono u w ≤ moveActualTotal high d v mono u w := by
  unfold moveRoundedTotal moveActualTotal monoCost roundedSlotCost
  exact add_le_add (roundedCost_le mono) (pair_move_rounded_total_le high d v u w)

theorem stay_actual_le_rounded {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) (heven : 2 ∣ d) :
    stayActualTotal high d v mono diag u w ≤
      stayRoundedTotal high d v mono diag u w + placementRoundingError (K := K) (M := M) (D := D) d := by
  have hm := cost_le_rounded_add mono
  have hd := cost_le_rounded_add diag
  have hp := pair_stay_total_le_rounded_add high d v u w heven
  unfold stayActualTotal stayRoundedTotal monoCost diagonalCost roundedSlotCost placementRoundingError
  nlinarith [hm, hd, hp]

theorem move_actual_le_rounded {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (_diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) :
    moveActualTotal high d v mono u w ≤
      moveRoundedTotal high d v mono u w + placementRoundingError (K := K) (M := M) (D := D) d := by
  have hm := cost_le_rounded_add mono
  have hp := pair_move_total_le_rounded_add high d v u w
  unfold moveActualTotal moveRoundedTotal monoCost roundedSlotCost placementRoundingError
  have hD : 0 ≤ (Fintype.card D : ℝ) := Nat.cast_nonneg _
  nlinarith [hm, hp, hD]

theorem chosen_le_global_average {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) (heven : 2 ∣ d) :
    chosenActualTotal high d v mono diag u w ≤
      (stayActualTotal high d v mono diag u w + moveActualTotal high d v mono u w) / 2 +
        placementRoundingError (K := K) (M := M) (D := D) d := by
  by_cases h : stayRoundedTotal high d v mono diag u w ≤ moveRoundedTotal high d v mono u w
  · have hs := stay_actual_le_rounded high d v mono diag u w heven
    have hr := move_rounded_le_actual high d v mono u w
    have hstay := stay_rounded_le_actual high d v mono diag u w heven
    simp [chosenActualTotal, chooseStay, h]
    nlinarith [hs, hr, hstay]
  · have hm := move_actual_le_rounded (D := D) high d v mono diag u w
    have hr := move_rounded_le_actual high d v mono u w
    have hstay := stay_rounded_le_actual high d v mono diag u w heven
    have hlt : moveRoundedTotal high d v mono u w ≤ stayRoundedTotal high d v mono diag u w :=
      le_of_lt (lt_of_not_ge h)
    simp [chosenActualTotal, chooseStay, h]
    nlinarith [hm, hr, hstay, hlt]

theorem global_placement_contraction {K M D : Type*} [Fintype K] [Fintype M] [Fintype D]
    (high : K → Bool) (d v : ℕ) (mono : M → ℕ) (diag : D → ℕ)
    (u w : K → Fin (Energy.mStar d) → ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (err : ℝ) (herr : 0 ≤ err)
    (hBalanced : (monoCost mono + diagonalCost diag + pairOldTotal d u w) / 2 ≤
      diagonalCost diag + pairOldTotal d u w + err) :
    chosenActualTotal high d v mono diag u w ≤
      Price.rho * (monoCost mono + diagonalCost diag + pairOldTotal d u w) + err +
        (Fintype.card K : ℝ) *
          (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ)) +
        placementRoundingError (K := K) (M := M) (D := D) d := by
  have hdiag : 0 ≤ diagonalCost diag := by
    unfold diagonalCost
    apply Finset.sum_nonneg
    intro i hi
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hContract := Energy.finite_balanced_contraction
    (monoCost mono) (diagonalCost diag)
    (fun k => pairOldCost d (u k) (w k))
    (fun k => pairAverageActual (high k) d (widthSum (u k)) (widthSum (w k)) v)
    (diagonalCost diag / 2) err
    (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ))
    hdiag herr (by linarith)
    (by
      intro k
      exact pair_average_old_bound (high k) d v (u k) (w k) hd heven hv hv')
    (by simpa [pairOldTotal] using hBalanced)
  have hChoose := chosen_le_global_average high d v mono diag u w heven
  have hChoose' : chosenActualTotal high d v mono diag u w ≤
      monoCost mono + diagonalCost diag / 2 +
        (∑ k, pairAverageActual (high k) d (widthSum (u k)) (widthSum (w k)) v) +
        placementRoundingError (K := K) (M := M) (D := D) d := by
    calc
      chosenActualTotal high d v mono diag u w ≤
          (stayActualTotal high d v mono diag u w + moveActualTotal high d v mono u w) / 2 +
            placementRoundingError (K := K) (M := M) (D := D) d := hChoose
      _ = monoCost mono + diagonalCost diag / 2 +
            (∑ k, pairAverageActual (high k) d (widthSum (u k)) (widthSum (w k)) v) +
            placementRoundingError (K := K) (M := M) (D := D) d := by
        unfold stayActualTotal moveActualTotal monoCost diagonalCost pairStayTotal pairMoveTotal
          pairAverageActual
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        ring
  have hContract' : monoCost mono + diagonalCost diag / 2 +
      (∑ k, pairAverageActual (high k) d (widthSum (u k)) (widthSum (w k)) v) ≤
        Price.rho * (monoCost mono + diagonalCost diag + pairOldTotal d u w) + err +
          (Fintype.card K : ℝ) *
            (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ)) := by
    simpa [pairOldTotal] using hContract
  linarith [hChoose', hContract']

theorem exists_shift_balanced_partition {S E : Type*} [Fintype S] [Nonempty S]
    [Fintype E] (bichromatic : S → E → Bool) (width : E → ℕ)
    (hHalf : ∀ e, 2 * (Finset.univ.filter (fun s : S => bichromatic s e = true)).card =
      Fintype.card S)
    (mono diagonal paired : S → ℝ)
    (hTotal : ∀ s, mono s + diagonal s + paired s = ∑ e, slotPower (width e))
    (hCross : ∀ s, diagonal s + paired s =
      ∑ e, if bichromatic s e = true then slotPower (width e) else 0) :
    ∃ s, (mono s + diagonal s + paired s) / 2 ≤
      diagonal s + paired s + (Fintype.card E : ℝ) / 2 := by
  obtain ⟨s, hs⟩ := Energy.exists_shift_floor_power_balance bichromatic width hHalf
  refine ⟨s, ?_⟩
  rw [hTotal s, hCross s]
  have hs' : (∑ e, slotPower (width e)) / 2 - (Fintype.card E : ℝ) / 2 ≤
      ∑ e, if bichromatic s e = true then slotPower (width e) else 0 := by
    simpa [slotPower] using hs
  linarith [hs']

set_option maxRecDepth 8192 in
theorem exists_global_placement_contraction {S E K M D : Type*}
    [Fintype S] [Nonempty S] [Fintype E] [Fintype K] [Fintype M] [Fintype D]
    (bichromatic : S → E → Bool) (oldWidth : E → ℕ)
    (hHalf : ∀ e, 2 * (Finset.univ.filter (fun s : S => bichromatic s e = true)).card =
      Fintype.card S)
    (d v : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d) (hv : 24 ≤ v) (hv' : v ≤ 131072)
    (high : S → K → Bool) (mono : S → M → ℕ) (diag : S → D → ℕ)
    (u w : S → K → Fin (Energy.mStar d) → ℕ)
    (hTotal : ∀ s, monoCost (mono s) + diagonalCost (diag s) +
      pairOldTotal d (u s) (w s) = ∑ e, slotPower (oldWidth e))
    (hCross : ∀ s, diagonalCost (diag s) + pairOldTotal d (u s) (w s) =
      ∑ e, if bichromatic s e = true then slotPower (oldWidth e) else 0) :
    ∃ s, chosenActualTotal (high s) d v (mono s) (diag s) (u s) (w s) ≤
      Price.rho * (monoCost (mono s) + diagonalCost (diag s) +
        pairOldTotal d (u s) (w s)) + (Fintype.card E : ℝ) / 2 +
        (Fintype.card K : ℝ) *
          (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ)) +
        placementRoundingError (K := K) (M := M) (D := D) d := by
  obtain ⟨s, hs⟩ := exists_shift_balanced_partition bichromatic oldWidth hHalf
    (fun s => monoCost (mono s)) (fun s => diagonalCost (diag s))
    (fun s => pairOldTotal d (u s) (w s)) hTotal hCross
  refine ⟨s, ?_⟩
  apply global_placement_contraction (high s) d v (mono s) (diag s) (u s) (w s)
    hd heven hv hv' ((Fintype.card E : ℝ) / 2) (by positivity) hs

end

end SuperlinearMcsp.GlobalPrice
