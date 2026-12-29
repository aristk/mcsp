/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic

set_option linter.unusedSectionVars false

/-!
# The reused matrix `H_z` is uniform (§4.2, "Reusing one matrix")

For a fixed `d = D_b v` and a matrix `E` (columns indexed by the inputs of the code, rows by its
outputs) such that the supports of `d` and of `E x` intersect for every `x ≠ 0`, the map
`z ↦ Eᵀ (z ⊙ d)` is onto.
-/

namespace DenseMcsp

open Matrix

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]

theorem parity_onto (E : Matrix ι L (ZMod 2)) (d : ι → ZMod 2)
    (hint : ∀ x : L → ZMod 2, x ≠ 0 → ∃ i, d i ≠ 0 ∧ (E.mulVec x) i ≠ 0) :
    Function.Surjective fun z : ι → ZMod 2 => E.transpose.mulVec (fun i => z i * d i) := by
  set M : Matrix L ι (ZMod 2) := E.transpose * Matrix.diagonal d with hM
  have hfun : (fun z : ι → ZMod 2 => E.transpose.mulVec (fun i => z i * d i)) =
      fun z => M.mulVec z := by
    funext z
    rw [hM, ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    simp [Matrix.mulVec_diagonal, mul_comm]
  rw [hfun]
  have hinj : Function.Injective M.transpose.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    obtain ⟨i, hdi, hEi⟩ := hint x hne
    have hx' : M.transpose.mulVec x = 0 := hx
    have : M.transpose = Matrix.diagonal d * E := by
      rw [hM, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    rw [this, ← Matrix.mulVec_mulVec] at hx'
    have := congrFun hx' i
    simp [Matrix.mulVec_diagonal] at this
    rcases this with h | h
    · exact hdi h
    · exact hEi h
  have hrank : M.rank = Fintype.card L := by
    rw [← Matrix.rank_transpose]
    rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj]
    simp
  have hrange : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_range_mulVecLin, hrank]
    simp
  intro y
  have : y ∈ LinearMap.range M.mulVecLin := by rw [hrange]; trivial
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

end DenseMcsp
