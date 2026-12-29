/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Shifts

set_option linter.unusedSectionVars false

/-!
# Lower tail for sums of independent bounded variables on a product of uniform spaces

Used for the group selection of §4.2 (equation `eq:hits`): the number of hits of a fixed basis
in a group is a sum of independent variables in `[0, P]`.
-/

namespace DenseMcsp

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable (G : Type) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [AddCommGroup G] [DecidableEq G] {κ : Type} [Fintype κ]

theorem lower_tail (f : κ → G → ℝ) (P : ℝ) (hP : 0 < P) (hf : ∀ j g, 0 ≤ f j g ∧ f j g ≤ P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : κ => unifMeasure G)).real
        {ω | ∑ j, f j (ω j) ≤ (∑ j, (∑ g, f j g) / Fintype.card G) - ε} ≤
      Real.exp (-2 * ε ^ 2 / (Fintype.card κ * P ^ 2)) := by
  set μ := Measure.pi (fun _ : κ => unifMeasure G) with hμ
  set m : κ → ℝ := fun j => (∑ g, f j g) / Fintype.card G with hm
  let Y : κ → G → ℝ := fun j h => -f j h - (-m j)
  have hmeas : ∀ j, Measurable (Y j) := fun j => measurable_of_finite _
  have hindep : iIndepFun (fun j (ω : κ → G) => Y j (ω j)) μ :=
    iIndepFun_pi (fun j => (hmeas j).aemeasurable)
  have hsub : ∀ j ∈ (Finset.univ : Finset κ),
      HasSubgaussianMGF (fun ω : κ → G => Y j (ω j)) ((‖(0 : ℝ) - (-P)‖₊ / 2) ^ 2) μ := by
    intro j _
    have h1 : HasSubgaussianMGF (fun h => -f j h - ∫ h', -f j h' ∂(unifMeasure G))
        ((‖(0 : ℝ) - (-P)‖₊ / 2) ^ 2) (unifMeasure G) := by
      refine hasSubgaussianMGF_of_mem_Icc (a := -P) (b := 0) (measurable_of_finite _).aemeasurable
        (Filter.Eventually.of_forall fun h => ?_)
      have := hf j h
      constructor <;> linarith [this.1, this.2]
    have hint : ∫ h', -f j h' ∂(unifMeasure G) = -m j := by
      rw [integral_unif, hm]
      simp [Finset.sum_neg_distrib, neg_div]
    rw [hint] at h1
    have h2 : (unifMeasure G) = μ.map (fun ω : κ → G => ω j) :=
      ((measurePreserving_eval (fun _ : κ => unifMeasure G) j).map_eq).symm
    have h3 : HasSubgaussianMGF (Y j) ((‖(0 : ℝ) - (-P)‖₊ / 2) ^ 2) (μ.map (fun ω : κ → G => ω j)) := by
      rw [← h2]; exact h1
    exact HasSubgaussianMGF.of_map (X := Y j) (Y := fun ω : κ → G => ω j)
      (measurable_pi_apply j).aemeasurable h3
  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hε
  have hset : {ω : κ → G | ∑ j, f j (ω j) ≤ (∑ j, m j) - ε} =
      {ω : κ → G | ε ≤ ∑ j ∈ Finset.univ, Y j (ω j)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine key.trans (le_of_eq ?_)
  congr 1
  have hc : ((∑ j : κ, (‖(0 : ℝ) - (-P)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = Fintype.card κ * P ^ 2 / 4 := by
    simp [abs_of_pos hP]
    ring
  rw [hc]
  by_cases hC : (Fintype.card κ : ℝ) = 0
  · simp [hC]
  · field_simp
    ring

end DenseMcsp
