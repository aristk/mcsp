/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic

set_option linter.unusedSectionVars false

/-!
# Random shifts balance the marked columns

The deviation estimate of §5.3 (equation `eq:shift`) for the load of one destination row.
-/

namespace DenseMcsp

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

section

variable (G : Type) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- The uniform probability measure on a finite type. -/
noncomputable def unifMeasure : Measure G := (Fintype.card G : ℝ≥0∞)⁻¹ • Measure.count

instance unifMeasure_prob : IsProbabilityMeasure (unifMeasure G) := by
  refine ⟨?_⟩
  rw [unifMeasure, smul_apply, Measure.count_univ]
  have : (Fintype.card G : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simpa using ENNReal.inv_mul_cancel this (ENNReal.natCast_ne_top _)

end

section

variable (G : Type) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [AddCommGroup G] [DecidableEq G] {κ : Type} [Fintype κ]

/-- The indicator that the shifted mark of column `j` lands on row `i`. -/
def loadVar (marks : κ → Finset G) (i : G) (j : κ) (h : G) : ℝ :=
  if i - h ∈ marks j then 1 else 0

theorem integral_unif (f : G → ℝ) :
    ∫ h, f h ∂(unifMeasure G) = (∑ h, f h) / Fintype.card G := by
  rw [unifMeasure, integral_smul_measure]
  simp [integral_count, div_eq_inv_mul]

end

section

variable (G : Type) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [AddCommGroup G] [DecidableEq G] {κ : Type} [Fintype κ]

theorem load_mean (marks : κ → Finset G) (i : G) (j : κ) :
    ∫ h, loadVar G marks i j h ∂(unifMeasure G) = ((marks j).card : ℝ) / Fintype.card G := by
  rw [integral_unif]
  congr 1
  have : ∑ h : G, loadVar G marks i j h = ∑ g : G, if g ∈ marks j then (1 : ℝ) else 0 :=
    Fintype.sum_equiv (Equiv.subLeft i) _ _ (fun h => by simp [loadVar])
  rw [this]
  simp

/-- The load of a destination row under independent uniform shifts has a sub-Gaussian
upper tail: the one-sided deviation `ε` of the sum of `C` independent indicators has
probability at most `exp(-2ε²/C)`. -/
theorem load_tail (marks : κ → Finset G) (i : G) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : κ => unifMeasure G)).real
        {ω | (∑ j, ((marks j).card : ℝ)) / Fintype.card G + ε ≤ ∑ j, loadVar G marks i j (ω j)} ≤
      Real.exp (-2 * ε ^ 2 / Fintype.card κ) := by
  set μ := Measure.pi (fun _ : κ => unifMeasure G) with hμ
  set m : κ → ℝ := fun j => ((marks j).card : ℝ) / Fintype.card G with hm
  let Y : κ → G → ℝ := fun j h => loadVar G marks i j h - m j
  have hmeas : ∀ j, Measurable (Y j) := fun j => measurable_of_finite _
  have hindep : iIndepFun (fun j (ω : κ → G) => Y j (ω j)) μ :=
    iIndepFun_pi (fun j => (hmeas j).aemeasurable)
  have hsub : ∀ j ∈ (Finset.univ : Finset (κ)),
      HasSubgaussianMGF (fun ω : κ → G => Y j (ω j)) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    intro j _
    have h1 : HasSubgaussianMGF (fun h => loadVar G marks i j h - ∫ h', loadVar G marks i j h' ∂(unifMeasure G))
        ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (unifMeasure G) := by
      refine hasSubgaussianMGF_of_mem_Icc (measurable_of_finite _).aemeasurable
        (Filter.Eventually.of_forall fun h => ?_)
      unfold loadVar; split_ifs <;> simp
    rw [load_mean] at h1
    have h2 : (unifMeasure G) = μ.map (fun ω : κ → G => ω j) :=
      ((measurePreserving_eval (fun _ : κ => unifMeasure G) j).map_eq).symm
    have h3 : HasSubgaussianMGF (Y j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) (μ.map (fun ω : κ → G => ω j)) := by
      rw [← h2]; exact h1
    exact HasSubgaussianMGF.of_map (X := Y j) (Y := fun ω : κ → G => ω j)
      (measurable_pi_apply j).aemeasurable h3
  have key := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hε
  have hset : {ω : κ → G | (∑ j, ((marks j).card : ℝ)) / Fintype.card G + ε ≤
        ∑ j, loadVar G marks i j (ω j)} =
      {ω : κ → G | ε ≤ ∑ j ∈ Finset.univ, Y j (ω j)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib]
    have : ∑ j : κ, m j = (∑ j, ((marks j).card : ℝ)) / Fintype.card G := by
      simp [hm, Finset.sum_div]
    rw [this]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine key.trans (le_of_eq ?_)
  congr 1
  have hc : ((∑ j : κ, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = Fintype.card κ / 4 := by
    simp
    ring
  rw [hc]
  by_cases hC : (Fintype.card κ : ℝ) = 0
  · simp [hC]
  · field_simp
    ring

end

end DenseMcsp
