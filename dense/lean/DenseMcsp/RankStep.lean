/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option linter.unusedSectionVars false

/-!
# The linear-algebra step of the rank invariant (§5.3)

If the marks of the current row together with everything else span the target, and the row
map `A` is injective on the image `V` of the annihilator of the rest, then the generated block
`F_i Aᵀ` fills the quotient by the rest. The proof is dual: a functional vanishing on the rest
and on the image of `φ ∘ Bm` is zero.
-/

namespace DenseMcsp

open Module

variable {K Q E F : Type*} [Field K] [AddCommGroup Q] [Module K Q] [AddCommGroup E]
  [Module K E] [AddCommGroup F] [Module K F]

theorem eq_top_of_dual {N : Submodule K Q}
    (h : ∀ f : Dual K Q, (∀ x ∈ N, f x = 0) → f = 0) : N = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  refine hf (h f fun x hx => ?_)
  have : f x ∈ N.map f := ⟨x, hx, rfl⟩
  rw [hmap] at this
  simpa using this

/-- One row of the invariant. `W` is the span of everything but the current marks; `φ` is the
row block `F_i`; `Bm` is `A_ξᵀ`. The hypothesis `hinj` says that the map `g ↦ g ∘ Bm` is
injective on `{f ∘ φ : f` vanishes on `W}`. -/
theorem rank_step (φ : E →ₗ[K] Q) (Bm : F →ₗ[K] E) (W : Submodule K Q)
    (hW : W ⊔ LinearMap.range φ = ⊤)
    (hinj : ∀ f : Dual K Q, (∀ w ∈ W, f w = 0) → (f.comp φ).comp Bm = 0 → f.comp φ = 0) :
    W ⊔ LinearMap.range (φ ∘ₗ Bm) = ⊤ := by
  refine eq_top_of_dual fun f hf => ?_
  have hW0 : ∀ w ∈ W, f w = 0 := fun w hw => hf w (Submodule.mem_sup_left hw)
  have h0 : (f.comp φ).comp Bm = 0 := by
    ext y
    exact hf _ (Submodule.mem_sup_right ⟨y, rfl⟩)
  have h1 := hinj f hW0 h0
  ext x
  have hx : x ∈ W ⊔ LinearMap.range φ := by rw [hW]; trivial
  obtain ⟨w, hw, r, ⟨e, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
  have : f (φ e) = 0 := by
    have := congrArg (fun g => g e) h1
    simpa using this
  simp [hW0 w hw, this]

/-- The invariant form: the processed blocks `G`, the marks `S` of the current row and the
marks `T` of the later rows span the target; the current row's marks lie in the image of its
block. -/
theorem rank_step_invariant (φ : E →ₗ[K] Q) (Bm : F →ₗ[K] E) (G S T : Submodule K Q)
    (hS : S ≤ LinearMap.range φ) (hspan : G ⊔ S ⊔ T = ⊤)
    (hinj : ∀ f : Dual K Q, (∀ w ∈ G ⊔ T, f w = 0) → (f.comp φ).comp Bm = 0 →
      f.comp φ = 0) :
    (G ⊔ LinearMap.range (φ ∘ₗ Bm)) ⊔ T = ⊤ := by
  have hW : (G ⊔ T) ⊔ LinearMap.range φ = ⊤ := by
    rw [eq_top_iff, ← hspan]
    refine sup_le (sup_le ?_ ?_) ?_
    · exact le_trans le_sup_left le_sup_left
    · exact le_trans hS le_sup_right
    · exact le_trans le_sup_right le_sup_left
  have := rank_step φ Bm (G ⊔ T) hW hinj
  rw [eq_top_iff] at this ⊢
  refine this.trans ?_
  refine sup_le (sup_le ?_ ?_) ?_
  · exact le_trans le_sup_left le_sup_left
  · exact le_sup_right
  · exact le_trans le_sup_right le_sup_left

end DenseMcsp
