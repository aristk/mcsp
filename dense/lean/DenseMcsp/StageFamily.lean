/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.BlockGroups
import DenseMcsp.StackInj

set_option linter.unusedSectionVars false

/-!
# The stage family as linear maps (§4.2)

A stage seed is a tuple of group choices and a matrix seed `z`; the observation is
`x ↦ (H_z · x|_{group i})_i`. Here the hypotheses of `stack_injective` are verified.
-/

namespace DenseMcsp

open Finset Module

variable {ι κ G : Type} {P : ℕ} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {b B : ℕ}

/-- The observation of a stage seed. -/
def ostage (off : κ → G → Fin P → ι) (D : Matrix ι' (Fin b) (ZMod 2))
    (E : Matrix ι' (κ × Fin P) (ZMod 2)) (s : (Fin B → (κ → G)) × (ι' → ZMod 2)) :
    (ι → ZMod 2) →ₗ[ZMod 2] (Fin B → Fin b → ZMod 2) :=
  LinearMap.pi fun i => (Hz D E s.2).mulVecLin.comp (resG (γb off (s.1 i)))

theorem ostage_apply (off : κ → G → Fin P → ι) (D : Matrix ι' (Fin b) (ZMod 2))
    (E : Matrix ι' (κ × Fin P) (ZMod 2)) (s : (Fin B → (κ → G)) × (ι' → ZMod 2))
    (x : ι → ZMod 2) (i : Fin B) :
    ostage off D E s x i = (Hz D E s.2).mulVec (resG (γb off (s.1 i)) x) := rfl

theorem ostage_surj_iff (off : κ → G → Fin P → ι) (D : Matrix ι' (Fin b) (ZMod 2))
    (E : Matrix ι' (κ × Fin P) (ZMod 2)) (s : (Fin B → (κ → G)) × (ι' → ZMod 2))
    (W : Submodule (ZMod 2) (ι → ZMod 2)) :
    Function.Surjective ((ostage off D E s).domRestrict W) ↔
      ∀ y : Fin B → Fin b → ZMod 2, ∃ w ∈ W, ∀ i, (Hz D E s.2).mulVec (resG (γb off (s.1 i)) w) = y i := by
  constructor
  · intro h y
    obtain ⟨w, hw⟩ := h y
    refine ⟨w, w.2, fun i => ?_⟩
    have := congrFun hw i
    simpa [ostage_apply] using this
  · intro h y
    obtain ⟨w, hw, hwy⟩ := h y
    refine ⟨⟨w, hw⟩, ?_⟩
    funext i
    simpa [ostage_apply] using hwy i

variable (G) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [AddCommGroup G] [DecidableEq G] [Inhabited G] {off : κ → G → Fin P → ι}

open Classical in
theorem stage_hstage (hs : BlockSpec G off) (hP : 0 < (P : ℝ))
    (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    (hint : ∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : κ × Fin P → ZMod 2, x ≠ 0 →
      ∃ i, (D.mulVec v) i ≠ 0 ∧ (E.mulVec x) i ≠ 0)
    (N0 κ' : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h2b : (2 * b : ℝ) ≤ (N0 : ℝ) / Fintype.card G - ε)
    (hκ : N0 + B * Fintype.card (κ × Fin P) ≤ κ')
    (W : Submodule (ZMod 2) (ι → ZMod 2)) (hW : κ' ≤ finrank (ZMod 2) W) :
    ((univ.filter fun s : (Fin B → (κ → G)) × (ι' → ZMod 2) =>
        ¬ Function.Surjective ((ostage off D E s).domRestrict W)).card : ℝ) ≤
      (B * Real.exp (-2 * ε ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)) + B * (1 / 2) ^ b) *
        Fintype.card ((Fin B → (κ → G)) × (ι' → ZMod 2)) := by
  have h := stage_block G hs hP D E hint W N0 hε h2b (hκ.trans hW)
  have e : (univ.filter fun s : (Fin B → (κ → G)) × (ι' → ZMod 2) =>
        ¬ Function.Surjective ((ostage off D E s).domRestrict W)) =
      univ.filter fun s : (Fin B → (κ → G)) × (ι' → ZMod 2) => ¬ ∀ y : Fin B → Fin b → ZMod 2,
        ∃ w ∈ W, ∀ i, (Hz D E s.2).mulVec (resG (γb off (s.1 i)) w) = y i := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ostage_surj_iff]
  rw [e]
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fun (α := Fin B), Fintype.card_fin]
  push_cast
  ring

end DenseMcsp
