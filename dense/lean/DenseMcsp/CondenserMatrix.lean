/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.RankBridge
import DenseMcsp.Lemma9Core

set_option linter.unusedSectionVars false

/-!
# From injectivity of matrices to `CondenserProp`

For a family of matrices `M ξ : τ × ι` and `Bm ξ = (M ξ)ᵀ`, the condenser property is equivalent to
"`M ξ` is injective on every subspace of dimension at most `R`, except for an `ε` fraction of `ξ`".
-/

namespace DenseMcsp

open Finset Module

variable {ι τ Ξ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] [Fintype Ξ]

/-- The vector representing a functional on `𝔽₂^ι`. -/
def xOf (g : Dual (ZMod 2) (ι → ZMod 2)) : ι → ZMod 2 := fun i => g (fun j => if i = j then 1 else 0)

theorem apply_eq_dot (g : Dual (ZMod 2) (ι → ZMod 2)) (y : ι → ZMod 2) :
    g y = xOf g ⬝ᵥ y := by
  rw [LinearMap.pi_apply_eq_sum_univ g y]
  simp [xOf, dotProduct, mul_comm]

theorem xOf_injective : Function.Injective (xOf : Dual (ZMod 2) (ι → ZMod 2) → ι → ZMod 2) := by
  intro g h hgh
  refine LinearMap.ext fun y => ?_
  rw [apply_eq_dot, apply_eq_dot, hgh]

theorem xOf_add (g h : Dual (ZMod 2) (ι → ZMod 2)) : xOf (g + h) = xOf g + xOf h := by
  funext i; simp [xOf]

theorem xOf_smul (c : ZMod 2) (g : Dual (ZMod 2) (ι → ZMod 2)) : xOf (c • g) = c • xOf g := by
  funext i; simp [xOf]

/-- `xOf` as a linear map. -/
def xLin : Dual (ZMod 2) (ι → ZMod 2) →ₗ[ZMod 2] (ι → ZMod 2) where
  toFun := xOf
  map_add' := xOf_add
  map_smul' c g := xOf_smul c g

theorem comp_transpose_eq_zero_iff (Mx : Matrix τ ι (ZMod 2)) (g : Dual (ZMod 2) (ι → ZMod 2)) :
    g.comp Mx.transpose.mulVecLin = 0 ↔ Mx.mulVec (xOf g) = 0 := by
  constructor
  · intro h
    funext t
    have hcol : Mx.transpose.mulVec (fun j => if t = j then 1 else 0) = fun i => Mx t i := by
      funext i; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have := LinearMap.congr_fun h (fun j => if t = j then 1 else 0)
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, hcol, LinearMap.zero_apply] at this
    rw [apply_eq_dot] at this
    simpa [Matrix.mulVec, dotProduct_comm] using this
  · intro h
    refine LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.zero_apply]
    rw [apply_eq_dot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h]
    simp

open Classical in
theorem condenser_of_injective (M : Ξ → Matrix τ ι (ZMod 2)) (R : ℕ) (ε : ℝ)
    (h : ∀ V0 : Submodule (ZMod 2) (ι → ZMod 2), finrank (ZMod 2) V0 ≤ R →
      ((univ.filter fun ξ : Ξ => ∃ x ∈ V0, x ≠ 0 ∧ (M ξ).mulVec x = 0).card : ℝ) ≤
        ε * Fintype.card Ξ) :
    CondenserProp (fun ξ => (M ξ).transpose.mulVecLin) R ε := by
  intro V hV
  refine le_trans ?_ (h (V.map xLin) ((Submodule.finrank_map_le _ _).trans hV))
  refine Nat.cast_le.mpr (Finset.card_le_card fun ξ hξ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
  push Not at hξ
  obtain ⟨g, hgV, hg0, hg⟩ := hξ
  refine ⟨xLin g, Submodule.mem_map_of_mem hgV, ?_, (comp_transpose_eq_zero_iff (M ξ) g).mp hg0⟩
  intro hx
  have h0 : xOf (0 : Dual (ZMod 2) (ι → ZMod 2)) = 0 := by funext i; simp [xOf]
  exact hg (xOf_injective (hx.trans h0.symm))

section Assemble

variable {κ G : Type} {P : ℕ} [Fintype κ] [DecidableEq κ] {ι' : Type} [Fintype ι'] [DecidableEq ι']
  {b B : ℕ} (G) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [AddCommGroup G] [DecidableEq G] [Inhabited G] {off : κ → G → Fin P → ι}

/-- The stacked observation `(stages, final sample)` as a linear map to a function space. -/
def Psi (off : κ → G → Fin P → ι) (D : Matrix ι' (Fin b) (ZMod 2))
    (E : Matrix ι' (κ × Fin P) (ZMod 2)) {j : ℕ} {G' : Type}
    (Ec : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j × G' → ZMod 2)) (T : ℕ)
    (ξ : (Fin T → ((Fin B → (κ → G)) × (ι' → ZMod 2))) × (Fin j → G')) :
    (ι → ZMod 2) →ₗ[ZMod 2] (((Fin T × Fin B × Fin b) ⊕ Fin j) → ZMod 2) :=
  LinearMap.pi fun a => match a with
    | Sum.inl (t, i, k) => (LinearMap.proj k : (Fin b → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp
        ((LinearMap.proj i : (Fin B → Fin b → ZMod 2) →ₗ[ZMod 2] (Fin b → ZMod 2)).comp
          (ostage off D E (ξ.1 t)))
    | Sum.inr i => (LinearMap.proj i : (Fin j → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp (ofinal Ec ξ.2)

theorem Psi_eq_zero_iff (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    {j : ℕ} {G' : Type} (Ec : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j × G' → ZMod 2)) (T : ℕ)
    (ξ : (Fin T → ((Fin B → (κ → G)) × (ι' → ZMod 2))) × (Fin j → G')) (x : ι → ZMod 2) :
    Psi G off D E Ec T ξ x = 0 ↔
      (∀ t, ostage off D E (ξ.1 t) x = 0) ∧ ofinal Ec ξ.2 x = 0 := by
  constructor
  · intro h
    refine ⟨fun t => ?_, ?_⟩
    · funext i; funext k
      exact congrFun h (Sum.inl (t, i, k))
    · funext i
      exact congrFun h (Sum.inr i)
  · rintro ⟨h1, h2⟩
    funext a
    rcases a with ⟨t, i, k⟩ | i
    · exact congrFun (congrFun (h1 t) i) k
    · exact congrFun h2 i

open Classical in
/-- Lemma 9 as `CondenserProp`, for the stacked block-group construction. -/
theorem lemma9_condenser (hs : BlockSpec G off) (hP : 0 < (P : ℝ))
    (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    (hint : ∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : κ × Fin P → ZMod 2, x ≠ 0 →
      ∃ i, (D.mulVec v) i ≠ 0 ∧ (E.mulVec x) i ≠ 0)
    (N0 κ' : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h2b : (2 * b : ℝ) ≤ (N0 : ℝ) / Fintype.card G - ε)
    (hκ : N0 + B * Fintype.card (κ × Fin P) ≤ κ')
    {j : ℕ} {G' : Type} [Fintype G'] [Nonempty G'] [DecidableEq G']
    (Ec : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j × G' → ZMod 2)) (w0 : ℕ)
    (hEc : ∀ x, x ≠ 0 → w0 ≤ (univ.filter fun p : Fin j × G' => Ec x p ≠ 0).card)
    (T : ℕ) (R : ℕ) (hTm : R ≤ κ' + T * (B * b)) :
    CondenserProp (fun ξ : (Fin T → ((Fin B → (κ → G)) × (ι' → ZMod 2))) × (Fin j → G') =>
        (LinearMap.toMatrix' (Psi G off D E Ec T ξ)).transpose.mulVecLin) R
      (T * (B * Real.exp (-2 * ε ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)) + B * (1 / 2) ^ b) +
        2 ^ κ' * Real.exp (-((w0 : ℝ) / Fintype.card G'))) := by
  refine condenser_of_injective _ R _ fun V0 hV0 => ?_
  have h := lemma9_core G hs hP D E hint N0 κ' hε h2b hκ Ec w0 hEc T V0 R hV0 hTm
  have hc : (Fintype.card ((Fin T → ((Fin B → (κ → G)) × (ι' → ZMod 2))) × (Fin j → G')) : ℝ) =
      (Fintype.card ((Fin B → (κ → G)) × (ι' → ZMod 2)) : ℝ) ^ T * Fintype.card (Fin j → G') := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  rw [hc]
  rw [mul_assoc] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  ext ξ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LinearMap.toMatrix'_mulVec,
    Psi_eq_zero_iff]

end Assemble

end DenseMcsp
