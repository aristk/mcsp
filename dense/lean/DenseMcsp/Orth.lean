/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Preimage
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.Basic

set_option linter.unusedSectionVars false

/-!
# Orthogonal complement of a subspace of `𝔽₂^L`

`|U^⊥| · 2^{dim U} = 2^L` for the dot product.
-/

namespace DenseMcsp

open Finset Module

variable {L : Type} [Fintype L] [DecidableEq L]

/-- Restriction of the dot product pairing to a subspace. -/
noncomputable def dotRestr (U : Submodule (ZMod 2) (L → ZMod 2)) :
    (L → ZMod 2) →ₗ[ZMod 2] Dual (ZMod 2) U :=
  U.subtype.dualMap ∘ₗ (Pi.basisFun (ZMod 2) L).toDual

theorem dotRestr_apply (U : Submodule (ZMod 2) (L → ZMod 2)) (y : L → ZMod 2) (u : U) :
    dotRestr U y u = y ⬝ᵥ (u : L → ZMod 2) := by
  have hy : y = ∑ i, y i • (Pi.basisFun (ZMod 2) L) i := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  simp only [dotRestr, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply]
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Basis.toDual_apply_right]
  simp

theorem dotRestr_surj (U : Submodule (ZMod 2) (L → ZMod 2)) :
    Function.Surjective (dotRestr U) := by
  have h1 : Function.Surjective U.subtype.dualMap :=
    LinearMap.dualMap_surjective_of_injective U.injective_subtype
  intro φ
  obtain ⟨ψ, hψ⟩ := h1 φ
  obtain ⟨y, rfl⟩ := (Pi.basisFun (ZMod 2) L).toDualEquiv.surjective ψ
  exact ⟨y, hψ⟩

/-- The orthogonal complement of `U` for the dot product, as a finset. -/
noncomputable def perp (U : Submodule (ZMod 2) (L → ZMod 2)) : Finset (L → ZMod 2) :=
  open Classical in Finset.univ.filter fun y => ∀ u ∈ U, y ⬝ᵥ u = 0

theorem card_perp_mul (U : Submodule (ZMod 2) (L → ZMod 2)) :
    (perp U).card * 2 ^ finrank (ZMod 2) U = 2 ^ Fintype.card L := by
  classical
  have hfin : Finite (Dual (ZMod 2) U) := Module.finite_of_finite (ZMod 2)
  let _ : Fintype (Dual (ZMod 2) U) := Fintype.ofFinite _
  have hperp : perp U = Finset.univ.filter fun y => dotRestr U y = 0 := by
    ext y
    simp only [perp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      ext u
      rw [dotRestr_apply]
      exact h u u.2
    · intro h u hu
      have := congrArg (fun φ => φ ⟨u, hu⟩) h
      simpa [dotRestr_apply] using this
  have := fiber_card_of_surj (dotRestr U).toAddMonoidHom (dotRestr_surj U) 0
  rw [hperp]
  have hQ : Fintype.card (Dual (ZMod 2) U) = 2 ^ finrank (ZMod 2) U := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Dual (ZMod 2) U), ZMod.card,
      Subspace.dual_finrank_eq]
  have hG : Fintype.card (L → ZMod 2) = 2 ^ Fintype.card L := by
    rw [Fintype.card_fun, ZMod.card]
  rw [hQ, hG] at this
  convert this using 3
  rfl

end DenseMcsp
