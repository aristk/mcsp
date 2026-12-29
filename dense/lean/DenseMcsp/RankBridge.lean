/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.RankRows

set_option linter.unusedSectionVars false

/-!
# From a seeded rank condenser to the rows of the invariant

Lemma 9 is stated here abstractly for a family `Bm : Ξ → F →ₗ E` of maps (the transposed row
maps `A_ξᵀ`): for every subspace `V` of the dual of `E` of dimension at most `R`, the fraction
of seeds for which `g ↦ g ∘ Bm ξ` is not injective on `V` is at most `ε`. A row of the
invariant then fails with probability at most `ε`, because the relevant `V` is the image of
the annihilator of the rest and has dimension at most the number of marks of the row.
-/

namespace DenseMcsp

open Module Finset Classical

variable {K Q E F : Type*} [Field K] [AddCommGroup Q] [Module K Q] [AddCommGroup E]
  [Module K E] [AddCommGroup F] [Module K F]

/-- Dimension of the annihilator of the rest: the marks of the row span the quotient. -/
theorem ann_finrank_le [FiniteDimensional K Q] (W S : Submodule K Q) (hWS : W ⊔ S = ⊤) :
    finrank K W.dualAnnihilator ≤ finrank K S := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h2 : finrank K Q = finrank K (W ⊔ S : Submodule K Q) := by rw [hWS, finrank_top]
  have h3 := Submodule.finrank_add_le_finrank_add_finrank W S
  omega

/-- The row of Lemma 9: the abstract statement for a family of maps. -/
def CondenserProp {Ξ : Type*} [Fintype Ξ] (Bm : Ξ → F →ₗ[K] E) (R : ℕ) (ε : ℝ) : Prop :=
  ∀ V : Submodule K (Dual K E), finrank K V ≤ R →
    ((univ.filter fun x : Ξ => ¬ ∀ g ∈ V, g.comp (Bm x) = 0 → g = 0).card : ℝ) ≤
      ε * Fintype.card Ξ

/-- Row failure probability: the hypothesis `hl7` of `rank_rows_failure` follows from the
condenser property. -/
theorem good_bad_card_le {Ξ : Type*} [Fintype Ξ] [DecidableEq Ξ] [FiniteDimensional K Q]
    (φ : E →ₗ[K] Q) (Bm : Ξ → F →ₗ[K] E) (R : ℕ) (ε : ℝ) (W S : Submodule K Q)
    (hWS : W ⊔ S = ⊤) (hS : finrank K S ≤ R) (hcond : CondenserProp Bm R ε) :
    ((univ.filter fun x : Ξ => ¬ ∀ f : Dual K Q, (∀ w ∈ W, f w = 0) →
        (f.comp φ).comp (Bm x) = 0 → f.comp φ = 0).card : ℝ) ≤ ε * Fintype.card Ξ := by
  classical
  let V : Submodule K (Dual K E) := (W.dualAnnihilator).map (Module.Dual.transpose φ)
  have hV : finrank K V ≤ R := by
    refine le_trans (Submodule.finrank_map_le _ _) ?_
    exact (ann_finrank_le W S hWS).trans hS
  refine le_trans ?_ (hcond V hV)
  refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  intro hinj
  refine hx fun f hf h0 => ?_
  have hfV : f.comp φ ∈ V := ⟨f, ?_, rfl⟩
  · exact hinj _ hfV h0
  · exact (Submodule.mem_dualAnnihilator f).mpr hf

section Rows

variable {Ξ : Type*} {B : ℕ} [Fintype Ξ] [DecidableEq Ξ] [Inhabited Ξ] [FiniteDimensional K Q]

/-- The seeds for which the generated blocks fail to span are a fraction at most `B ε` of all
seed vectors, if every row map is a condenser for subspaces of dimension at most the number of
marks of the row. -/
theorem rank_rows_condenser (φ : ℕ → E →ₗ[K] Q) (Bm : ℕ → Ξ → F →ₗ[K] E)
    (S : ℕ → Submodule K Q) (R : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hS : ∀ i < B, S i ≤ LinearMap.range (φ i)) (hSB : S B = ⊥)
    (h0 : S 0 ⊔ Ts S B 0 = ⊤) (hdim : ∀ i < B, finrank K (S i) ≤ R)
    (hcond : ∀ i < B, CondenserProp (Bm i) R ε) :
    ((univ.filter fun ξ : Fin B → Ξ => Gs φ Bm ξ B ≠ ⊤).card : ℝ) ≤
      B * ε * (Fintype.card Ξ : ℝ) ^ B := by
  refine rank_rows_failure φ Bm S ε hS hSB h0 hε fun i η hη => ?_
  have hWS : (Gs φ Bm η i ⊔ Ts S B i) ⊔ S i = ⊤ := by
    rw [← hη]
    ac_rfl
  have := good_bad_card_le (φ i) (Bm i) R ε (Gs φ Bm η i ⊔ Ts S B i) (S i) hWS
    (hdim i i.2) (hcond i i.2)
  refine le_trans (Nat.cast_le.mpr (card_le_card fun x hx => ?_)) this
  have hx' := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hall
  apply hx'
  intro f hf h0
  rw [Gs_update] at hf
  have hseed : seed (Function.update η i x) i = x := by simp [seed]
  rw [hseed] at h0
  exact hall f hf h0

end Rows

end DenseMcsp
