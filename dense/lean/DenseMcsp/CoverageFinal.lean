/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Coverage
import DenseMcsp.ShiftCount
import DenseMcsp.TableAssembly

set_option linter.unusedSectionVars false

/-!
# Coverage with explicit balance and condenser parameters (§5.3)
-/

namespace DenseMcsp

open Finset Module

variable {cols G T Q : Type} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] [AddCommGroup T] [Module (ZMod 2) T] [Fintype T] [AddCommGroup Q]
  [Module (ZMod 2) Q] [Fintype Q] [DecidableEq Q] {B : ℕ} {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ]
  [Inhabited Ξ] [FiniteDimensional (ZMod 2) Q]
  [MeasurableSpace G] [DiscreteMeasurableSpace G] [Nonempty G]

open Classical in
theorem coverage_final (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (hF : Function.Surjective F)
    (e : G ≃ Fin B) (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (b : Q) (R : ℕ) (εd : ℝ)
    (hεd : 0 ≤ εd) (ε : ℝ) (hε : 0 ≤ ε)
    (hR : (finrank (ZMod 2) Q : ℝ) / Fintype.card G + εd ≤ R + 1)
    (hcond : CondenserProp Am R ε) :
    (1 - Fintype.card G * Real.exp (-2 * εd ^ 2 / Fintype.card cols) - B * ε) *
        Fintype.card (cols → G) * (Fintype.card Ξ : ℝ) ^ B * (Fintype.card T : ℝ) ^ B ≤
      ((univ.filter fun ω : (cols → G) × (Fin B → Ξ) × (Fin B → T) =>
          F (tableX e Am ω.1 ω.2.1 ω.2.2) = b).card : ℝ) * Fintype.card Q := by
  obtain ⟨P, hPcard, hPspan⟩ := exists_marks F hF
  have hGB : Fintype.card G = B := by simpa using Fintype.card_congr e
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hR' : (P.card : ℝ) / Fintype.card G + εd ≤ R + 1 := by
    refine le_trans ?_ hR
    have : (P.card : ℝ) ≤ finrank (ZMod 2) Q := by exact_mod_cast hPcard
    have := div_le_div_of_nonneg_right this hGpos.le
    linarith
  have hunb := unbalanced_shifts P e R εd hεd hR'
  set Hg : Finset (cols → G) := univ.filter fun h => ¬ ∃ i : G, R < (P.filter fun p => rowOf e h p = e i).card
    with hHg
  have hcard : (Fintype.card (cols → G) : ℝ) - Hg.card =
      ((univ.filter fun h : cols → G => ∃ i : G, R < (P.filter fun p => rowOf e h p = e i).card).card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (cols → G)))
      (fun h => ∃ i : G, R < (P.filter fun p => rowOf e h p = e i).card)
    rw [Finset.card_univ] at this
    have h2 : (Hg.card : ℝ) + ((univ.filter fun h : cols → G =>
        ∃ i : G, R < (P.filter fun p => rowOf e h p = e i).card).card : ℝ) =
        Fintype.card (cols → G) := by
      rw [hHg]; exact_mod_cast (add_comm _ _).trans this
    linarith
  have hbad : (Fintype.card (cols → G) : ℝ) - Hg.card ≤
      B * Real.exp (-2 * εd ^ 2 / Fintype.card cols) * Fintype.card (cols → G) := by
    rw [hcard, Fintype.card_fun]
    push_cast
    have hGBr : (Fintype.card G : ℝ) = B := by exact_mod_cast hGB
    rw [hGBr] at hunb ⊢
    exact hunb
  have hδ : (0 : ℝ) ≤ Real.exp (-2 * εd ^ 2 / Fintype.card cols) := (Real.exp_pos _).le
  have hseeds : ∀ h ∈ Hg,
      ((univ.filter fun ξ : Fin B → Ξ => ¬ Function.Surjective (dataMap F e Am h ξ)).card : ℝ) ≤
        B * ε * (Fintype.card Ξ : ℝ) ^ B := by
    intro h hh
    have hload : ∀ i : Fin B, (P.filter fun p => rowOf e h p = i).card ≤ R := by
      intro i
      have : ¬ ∃ g : G, R < (P.filter fun p => rowOf e h p = e g).card :=
        (Finset.mem_filter.mp hh).2
      push Not at this
      simpa using this (e.symm i)
    have key := fraction_not_onto F e Am h P hPspan R hload ε hε hcond
    convert key using 3
    ext; simp
  have := coverage_count F e Am b Hg (Real.exp (-2 * εd ^ 2 / Fintype.card cols)) ε
    hδ hε hbad hseeds
  rw [hGB]
  exact this

end DenseMcsp
