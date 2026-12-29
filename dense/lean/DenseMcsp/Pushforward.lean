/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CellReduce
import DenseMcsp.CoverageFinal

set_option linter.unusedSectionVars false

/-!
# The distribution `ν` as the image of the uniform measure on the data (§5.2)
-/

namespace DenseMcsp

open Finset Module Research.B2

variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- The image weights of `tab : Ω → (ι → Bool)` under the uniform measure on `Ω`. -/
noncomputable def pushW (tab : Ω → (ι → Bool)) (X : ι → Bool) : ℝ :=
  ((univ.filter fun ω : Ω => tab ω = X).card : ℝ) / Fintype.card Ω

theorem pushW_nonneg (tab : Ω → (ι → Bool)) (X : ι → Bool) : 0 ≤ pushW tab X :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem pushW_sum [Nonempty Ω] (tab : Ω → (ι → Bool)) : ∑ X, pushW tab X = 1 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset Ω)) (t := (univ : Finset (ι → Bool)))
    (f := tab) (fun _ _ => Finset.mem_univ _)
  have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  unfold pushW
  rw [← Finset.sum_div]
  rw [div_eq_one_iff_eq hpos.ne']
  rw [Finset.card_univ] at h
  exact_mod_cast h.symm

theorem pushW_pos (tab : Ω → (ι → Bool)) (X : ι → Bool) (h : 0 < pushW tab X) :
    ∃ ω, tab ω = X := by
  by_contra hne
  push Not at hne
  have : (univ.filter fun ω : Ω => tab ω = X) = ∅ := by
    ext ω; simp [hne ω]
  simp [pushW, this] at h

theorem mass_push (tab : Ω → (ι → Bool)) (P : (ι → Bool) → Prop) [DecidablePred P] :
    mass (pushW tab) P = ((univ.filter fun ω : Ω => P (tab ω)).card : ℝ) / Fintype.card Ω := by
  classical
  unfold mass pushW
  simp only [mul_div_assoc']
  rw [← Finset.sum_div]
  congr 1
  have : ∀ X : ι → Bool, ind (P X) * ((univ.filter fun ω : Ω => tab ω = X).card : ℝ) =
      ∑ ω ∈ univ.filter (fun ω : Ω => tab ω = X), ind (P (tab ω)) := by
    intro X
    rw [Finset.sum_congr rfl (fun ω hω => by rw [(Finset.mem_filter.mp hω).2])]
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp only [this]
  rw [Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_univ (tab ω))]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [ind]

section Assembly

variable {n : ℕ} {cols G T Ξ : Type} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] [AddCommGroup T] [Module (ZMod 2) T] [Fintype T] [Fintype Ξ] [DecidableEq Ξ]
  [Inhabited Ξ] [MeasurableSpace G] [DiscreteMeasurableSpace G] [Nonempty G] {B : ℕ}

theorem val_decide_one (z : ZMod 2) : val (decide (z = 1)) = z := by
  have : ∀ z : ZMod 2, val (decide (z = 1)) = z := by decide
  exact this z

/-- The table of a draw `ω = (shifts, seeds, data)` as a table on `n` address bits. -/
def tabOf (adr : Bits n ≃ cols × G) (e : G ≃ Fin B) (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2))
    (ω : (cols → G) × (Fin B → Ξ) × (Fin B → T)) : Table n :=
  fun a => decide (tableX e Am ω.1 ω.2.1 ω.2.2 (adr a) = 1)

open Classical in
theorem nu_of_parts (adr : Bits n ≃ cols × G) (e : G ≃ Fin B)
    (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (s : ℕ)
    (hsupp : ∀ ω, MCSP (tabOf adr e Am ω) s) (R q0 : ℕ) (εd ε α : ℝ) (hεd : 0 ≤ εd) (hε : 0 ≤ ε)
    (hR : (q0 : ℝ) / Fintype.card G + εd ≤ R + 1) (hcond : CondenserProp Am R ε)
    (hα : Fintype.card G * Real.exp (-2 * εd ^ 2 / Fintype.card cols) + B * ε ≤ α) :
    ∃ ν : Table n → ℝ, (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧ (∀ x, 0 < ν x → MCSP x s) ∧
      ∀ E : System (Bits n), E.length ≤ q0 → (1 - α) * U (InCell E) ≤ mass ν (InCell E) := by
  refine ⟨pushW (tabOf adr e Am), pushW_nonneg _, pushW_sum _, ?_, ?_⟩
  · intro x hx
    obtain ⟨ω, rfl⟩ := pushW_pos _ x hx
    exact hsupp ω
  · intro E hE
    refine cell_mass_of_cover _ (pushW_nonneg _) α q0 ?_ E hE
    intro q hq F hF b
    let F' : (cols × G → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2) :=
      F.comp (LinearMap.funLeft (ZMod 2) (ZMod 2) adr)
    have hF' : Function.Surjective F' := by
      intro y
      obtain ⟨x, hx⟩ := hF y
      refine ⟨fun p => x (adr.symm p), ?_⟩
      simp only [F', LinearMap.comp_apply]
      convert hx using 2
      funext a
      simp [LinearMap.funLeft_apply]
    have hset : (univ.filter fun ω : (cols → G) × (Fin B → Ξ) × (Fin B → T) =>
        F (fun i => val (tabOf adr e Am ω i)) = b) =
        univ.filter fun ω : (cols → G) × (Fin B → Ξ) × (Fin B → T) =>
          F' (tableX e Am ω.1 ω.2.1 ω.2.2) = b := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, F', LinearMap.comp_apply]
      have : (fun i => val (tabOf adr e Am ω i)) =
          LinearMap.funLeft (ZMod 2) (ZMod 2) adr (tableX e Am ω.1 ω.2.1 ω.2.2) := by
        funext i
        simp [tabOf, val_decide_one, LinearMap.funLeft_apply]
      rw [this]
    rw [mass_push (tabOf adr e Am) (fun X : Table n => F (fun i => val (X i)) = b)]
    simp only [hset]
    have hq' : (finrank (ZMod 2) (Fin q → ZMod 2) : ℝ) / Fintype.card G + εd ≤ R + 1 := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      refine le_trans ?_ hR
      have : (q : ℝ) ≤ q0 := by exact_mod_cast hq
      have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
      have := div_le_div_of_nonneg_right this hGpos.le
      linarith
    have hcov := coverage_final F' hF' e Am b R εd hεd ε hε hq' hcond
    have hQ : (Fintype.card (Fin q → ZMod 2) : ℝ) = 2 ^ q := by simp
    have hΩ : (Fintype.card ((cols → G) × (Fin B → Ξ) × (Fin B → T)) : ℝ) =
        Fintype.card (cols → G) * (Fintype.card Ξ : ℝ) ^ B * (Fintype.card T : ℝ) ^ B := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun (α := Fin B), Fintype.card_fun (α := Fin B),
        Fintype.card_fin]
      push_cast; ring
    have hΩpos : (0 : ℝ) < Fintype.card ((cols → G) × (Fin B → Ξ) × (Fin B → T)) := by
      exact_mod_cast Fintype.card_pos
    rw [hΩ] at hΩpos ⊢
    rw [hQ] at hcov
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hΩpos]
    have h1 : 1 - α ≤ 1 - Fintype.card G * Real.exp (-2 * εd ^ 2 / Fintype.card cols) - B * ε := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hΩpos.le
    nlinarith [h2, hcov]

end Assembly

end DenseMcsp
