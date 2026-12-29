/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.RankBridge

set_option linter.unusedSectionVars false

/-!
# `CondenserProp` is invariant under linear re-indexing of both spaces
-/

namespace DenseMcsp

open Module Finset Classical

variable {K E E' F F' : Type*} [Field K] [AddCommGroup E] [Module K E] [AddCommGroup E']
  [Module K E'] [AddCommGroup F] [Module K F] [AddCommGroup F'] [Module K F']

theorem CondenserProp.reindex {Ξ : Type*} [Fintype Ξ] {Bm : Ξ → F →ₗ[K] E} {R : ℕ} {ε : ℝ}
    (h : CondenserProp Bm R ε) (eF : F' ≃ₗ[K] F) (eE : E ≃ₗ[K] E') :
    CondenserProp (fun ξ => (eE : E →ₗ[K] E').comp ((Bm ξ).comp (eF : F' →ₗ[K] F))) R ε := by
  intro V hV
  let φ : Dual K E' →ₗ[K] Dual K E := LinearMap.lcomp K K (eE : E →ₗ[K] E')
  have hφ : Function.Injective φ := by
    intro g g' hg
    ext y
    have := congrArg (fun f => f (eE.symm y)) hg
    simpa [φ] using this
  have hfin : finrank K (V.map φ) ≤ R :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective φ hφ V).symm).trans_le hV
  refine le_trans ?_ (h (V.map φ) hfin)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ξ hξ => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
  push Not at hξ ⊢
  obtain ⟨g, hgV, hg0, hg⟩ := hξ
  refine ⟨φ g, Submodule.mem_map_of_mem hgV, ?_, fun h0 => hg (hφ (by simpa using h0))⟩
  ext x
  have := LinearMap.congr_fun hg0 (eF.symm x)
  simpa [φ, LinearMap.lcomp] using this

end DenseMcsp
