/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Shifts
import DenseMcsp.TableAssembly

set_option linter.unusedSectionVars false

/-!
# Counting form of the shift estimate
-/

namespace DenseMcsp

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

variable (G : Type) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  {κ : Type} [Fintype κ]

theorem unif_real_singleton (g : G) : (unifMeasure G).real {g} = 1 / Fintype.card G := by
  have hc : (Fintype.card G : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Measure.real, unifMeasure, smul_apply, Measure.count_singleton']
  simp
  exact MeasurableSet.of_discrete

/-- The mass of a point under the product of uniform measures. -/
theorem pi_unif_real_singleton (ω : κ → G) :
    (Measure.pi (fun _ : κ => unifMeasure G)).real {ω} =
      (1 / (Fintype.card G : ℝ)) ^ Fintype.card κ := by
  have h : ∀ j : κ, (unifMeasure G {ω j}).toReal = 1 / Fintype.card G :=
    fun j => unif_real_singleton G (ω j)
  rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
  simp [h]

theorem card_le_of_real (S : Finset (κ → G)) (p : ℝ)
    (h : (Measure.pi (fun _ : κ => unifMeasure G)).real (S : Set (κ → G)) ≤ p) :
    (S.card : ℝ) ≤ p * (Fintype.card G : ℝ) ^ Fintype.card κ := by
  rw [← sum_measureReal_singleton] at h
  simp only [pi_unif_real_singleton, Finset.sum_const, nsmul_eq_mul] at h
  have hpos : (0 : ℝ) < (Fintype.card G : ℝ) ^ Fintype.card κ := by
    have : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    positivity
  rw [one_div, inv_pow] at h
  rw [← div_le_iff₀ hpos]
  have := (mul_inv_le_iff₀ hpos).mp (by simpa [div_eq_mul_inv] using h)
  rw [div_le_iff₀ hpos]
  exact this

section Load

variable {cols G : Type} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] {B : ℕ}

/-- The marks in column `j` as a set of rows. -/
def marksOf (P : Finset (cols × G)) (j : cols) : Finset G := Finset.univ.filter fun v => (j, v) ∈ P

theorem load_eq (P : Finset (cols × G)) (e : G ≃ Fin B) (h : cols → G) (i : G) :
    ((P.filter fun p => rowOf e h p = e i).card : ℝ) =
      ∑ j, loadVar G (marksOf P) i j (h j) := by
  classical
  have himg : P.filter (fun p => rowOf e h p = e i) =
      (Finset.univ.filter fun j : cols => (j, i - h j) ∈ P).image fun j => (j, i - h j) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hp, hr⟩
      have h2 : p.2 + h p.1 = i := e.injective hr
      refine ⟨p.1, ?_, ?_⟩
      · have : i - h p.1 = p.2 := by rw [← h2]; abel
        rw [this]; exact hp
      · ext
        · rfl
        · show i - h p.1 = p.2
          rw [← h2]; abel
    · rintro ⟨j, hj, rfl⟩
      refine ⟨hj, ?_⟩
      simp [rowOf]
  have h1 : (P.filter fun p => rowOf e h p = e i).card =
      ∑ j : cols, if (j, i - h j) ∈ P then 1 else 0 := by
    rw [himg, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1),
      Finset.card_filter]
  rw [h1]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [loadVar, marksOf]

end Load

section Balanced

variable {cols G : Type} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G] {B : ℕ}

theorem sum_marksOf_card (P : Finset (cols × G)) : ∑ j, (marksOf P j).card = P.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold marksOf
  refine Finset.card_bij (fun v _ => (j, v)) (fun v hv => ?_) (fun a _ b _ h => (Prod.mk.inj h).2)
    (fun p hp => ⟨p.2, ?_, ?_⟩)
  · simpa using hv
  · simp only [Finset.mem_filter] at hp
    have hpj : (j, p.2) = p := by ext <;> simp [hp.2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hpj]; exact hp.1
  · simp only [Finset.mem_filter] at hp
    ext <;> simp [hp.2]

/-- Union bound: the fraction of shift vectors for which some array row carries more than `R`
marks is at most `B e^{-2ε²/|cols|}`, provided `|P|/|G| + ε ≤ R + 1`. -/
theorem unbalanced_shifts (P : Finset (cols × G)) (e : G ≃ Fin B) (R : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hR : (P.card : ℝ) / Fintype.card G + ε ≤ R + 1) :
    ((Finset.univ.filter fun h : cols → G =>
        ∃ i : G, R < (P.filter fun p => rowOf e h p = e i).card).card : ℝ) ≤
      Fintype.card G * Real.exp (-2 * ε ^ 2 / Fintype.card cols) * (Fintype.card G : ℝ) ^ Fintype.card cols := by
  classical
  have hrow : ∀ i : G, (((Finset.univ.filter fun h : cols → G =>
        R < (P.filter fun p => rowOf e h p = e i).card).card : ℕ) : ℝ) ≤
      Real.exp (-2 * ε ^ 2 / Fintype.card cols) * (Fintype.card G : ℝ) ^ Fintype.card cols := by
    intro i
    refine card_le_of_real G _ _ ?_
    refine le_trans (measureReal_mono ?_) (load_tail G (marksOf P) i hε)
    intro h hh
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hh ⊢
    have h1 := load_eq P e h i
    have h2 : (R + 1 : ℝ) ≤ ((P.filter fun p => rowOf e h p = e i).card : ℝ) := by exact_mod_cast hh
    have h3 : (∑ j, ((marksOf P j).card : ℝ)) = P.card := by exact_mod_cast sum_marksOf_card P
    rw [h3]
    linarith
  have hsub : (Finset.univ.filter fun h : cols → G =>
        ∃ i : G, R < (P.filter fun p => rowOf e h p = e i).card) ⊆
      Finset.univ.biUnion fun i : G => Finset.univ.filter fun h : cols → G =>
        R < (P.filter fun p => rowOf e h p = e i).card := by
    intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hh ⊢
    exact hh
  calc ((Finset.univ.filter fun h : cols → G =>
        ∃ i : G, R < (P.filter fun p => rowOf e h p = e i).card).card : ℝ)
      ≤ ((Finset.univ.biUnion fun i : G => Finset.univ.filter fun h : cols → G =>
          R < (P.filter fun p => rowOf e h p = e i).card).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ i : G, (((Finset.univ.filter fun h : cols → G =>
          R < (P.filter fun p => rowOf e h p = e i).card).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i : G, Real.exp (-2 * ε ^ 2 / Fintype.card cols) * (Fintype.card G : ℝ) ^ Fintype.card cols :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = Fintype.card G * Real.exp (-2 * ε ^ 2 / Fintype.card cols) * (Fintype.card G : ℝ) ^ Fintype.card cols := by
        simp [Finset.sum_const]; ring

end Balanced

end DenseMcsp
