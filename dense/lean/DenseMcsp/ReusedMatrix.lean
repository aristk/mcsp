/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.BadProjection
import DenseMcsp.ParityOnto

set_option linter.unusedSectionVars false

/-!
# The reused matrix `H_z = Dᵀ diag(z) E` (§4.2, "Reusing one matrix")

If the images of `D` and of `E` have intersecting supports, `z ↦ H_zᵀ v` is onto for each
`v ≠ 0`, hence `H_z` maps a subspace `U` onto `𝔽₂^b` for all but a `2^{b-dim U}` fraction of `z`.
-/

namespace DenseMcsp

open Finset Module

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L] {b : ℕ}

/-- The matrix `H_z = Dᵀ diag(z) E`. -/
def Hz (D : Matrix ι (Fin b) (ZMod 2)) (E : Matrix ι L (ZMod 2)) (z : ι → ZMod 2) :
    Matrix (Fin b) L (ZMod 2) :=
  D.transpose * Matrix.diagonal z * E

theorem Hz_transpose_mulVec (D : Matrix ι (Fin b) (ZMod 2)) (E : Matrix ι L (ZMod 2))
    (z : ι → ZMod 2) (v : Fin b → ZMod 2) :
    (Hz D E z).transpose.mulVec v = E.transpose.mulVec (fun i => z i * (D.mulVec v) i) := by
  unfold Hz
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext i
  simp [Matrix.mulVec_diagonal]

theorem reused_matrix (D : Matrix ι (Fin b) (ZMod 2)) (E : Matrix ι L (ZMod 2))
    (hint : ∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : L → ZMod 2, x ≠ 0 →
      ∃ i, (D.mulVec v) i ≠ 0 ∧ (E.mulVec x) i ≠ 0)
    (U : Submodule (ZMod 2) (L → ZMod 2)) :
    (open Classical in
      (univ.filter fun z : ι → ZMod 2 => ¬ ∀ w : Fin b → ZMod 2,
        ∃ u ∈ U, (Hz D E z).mulVec u = w).card) * 2 ^ finrank (ZMod 2) U ≤
      2 ^ b * Fintype.card (ι → ZMod 2) := by
  let g : (Fin b → ZMod 2) → (ι → ZMod 2) →+ (L → ZMod 2) := fun v =>
    { toFun := fun z => E.transpose.mulVec (fun i => z i * (D.mulVec v) i)
      map_zero' := by
        have : (fun i : ι => (0 : ι → ZMod 2) i * (D.mulVec v) i) = 0 := by funext i; simp
        simp only [this, Matrix.mulVec_zero]
      map_add' := by
        intro z z'
        rw [← Matrix.mulVec_add]
        congr 1
        funext i
        simp [add_mul] }
  refine bad_projection U (Hz D E) g ?_ ?_
  · intro v _ z
    exact Hz_transpose_mulVec D E z v
  · intro v hv
    exact parity_onto E (D.mulVec v) (fun x hx => by
      obtain ⟨i, h1, h2⟩ := hint v hv x hx
      exact ⟨i, h1, h2⟩)

end DenseMcsp
