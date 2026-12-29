/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.StackInj

set_option linter.unusedSectionVars false

/-!
# Coordinates that form a basis of a subspace (§4.2, "Selecting the groups")

For `W ≤ 𝔽₂^M` there is a set `C` of `dim W` coordinates such that the restriction `W → 𝔽₂^C`
is onto.
-/

namespace DenseMcsp

open Finset Module

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Restriction of a vector to a set of coordinates. -/
def restr (C : Finset (ι)) (x : ι → ZMod 2) : C → ZMod 2 := fun c => x c

theorem exists_coord_basis (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    ∃ C : Finset (ι), C.card = finrank (ZMod 2) W ∧
      ∀ y : C → ZMod 2, ∃ w ∈ W, restr C w = y := by
  classical
  let φ : ι → Dual (ZMod 2) W := fun c =>
    (LinearMap.proj c : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp W.subtype
  have hφapp : ∀ c (w : W), φ c w = (w : ι → ZMod 2) c := fun c w => rfl
  -- the functionals span the dual
  have hspan : Submodule.span (ZMod 2) (Set.range φ) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hsurj : Function.Surjective W.subtype.dualMap :=
      LinearMap.dualMap_surjective_of_injective W.injective_subtype
    obtain ⟨ψ, hψ⟩ := hsurj f
    have hf : f = ∑ c, ψ (Pi.single c 1) • φ c := by
      ext w
      rw [← hψ]
      simp only [LinearMap.dualMap_apply, Submodule.subtype_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, hφapp, smul_eq_mul]
      have hw : (w : ι → ZMod 2) = ∑ c, (w : ι → ZMod 2) c • (Pi.single c 1 : ι → ZMod 2) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hf]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  obtain ⟨b, hbt, hbspan, hli⟩ := exists_linearIndependent (ZMod 2) (Set.range φ)
  have : Finite b := hli.finite
  have : Fintype b := Fintype.ofFinite b
  choose g hg using fun x : b => hbt x.2
  have hbcard : Fintype.card b = finrank (ZMod 2) W := by
    have h1 : Submodule.span (ZMod 2) b = ⊤ := by rw [hbspan, hspan]
    have := finrank_span_eq_card hli
    rw [Subtype.range_coe, h1, finrank_top, Subspace.dual_finrank_eq] at this
    exact this.symm
  have hginj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    rw [← hg x, ← hg y, hxy]
  set C : Finset (ι) := Finset.univ.image g with hC
  refine ⟨C, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, hbcard]
  · let Ψ : W →ₗ[ZMod 2] (C → ZMod 2) :=
      LinearMap.pi fun c => φ c
    have hinj : Function.Injective Ψ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      rw [← Module.forall_dual_apply_eq_zero_iff (ZMod 2) w]
      intro f
      have hf : f ∈ Submodule.span (ZMod 2) b := by rw [hbspan, hspan]; trivial
      refine Submodule.span_induction (p := fun f _ => f w = 0) ?_ ?_ ?_ ?_ hf
      · intro x hx
        have : x = φ (g ⟨x, hx⟩) := (hg ⟨x, hx⟩).symm
        rw [this]
        exact congrFun hw ⟨g ⟨x, hx⟩, by rw [hC]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx]
    have hcard : finrank (ZMod 2) W = finrank (ZMod 2) (C → ZMod 2) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hC, Finset.card_image_of_injective _ hginj,
        Finset.card_univ, hbcard]
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).1 hinj
    intro y
    obtain ⟨w, hw⟩ := hsurj y
    exact ⟨w, w.2, hw⟩

end DenseMcsp
