/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.Abel

set_option linter.unusedSectionVars false

/-!
# Correcting the output blocks in order (§4.2)

If each stage `i` is onto when restricted to the vectors of `W` that every earlier stage kills,
then the joint map of all stages is onto on `W`.
-/

namespace DenseMcsp

variable {K V T : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T]

theorem triangular_onto (W : Submodule K V) (f : ℕ → V →ₗ[K] T)
    (h : ∀ i, ∀ t : T, ∃ w ∈ W, (∀ j < i, f j w = 0) ∧ f i w = t) (n : ℕ) (y : ℕ → T) :
    ∃ w ∈ W, ∀ i < n, f i w = y i := by
  induction n with
  | zero => exact ⟨0, W.zero_mem, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨w0, hw0, hw0f⟩ := ih
    obtain ⟨u, hu, hu0, hun⟩ := h n (y n - f n w0)
    refine ⟨w0 + u, W.add_mem hw0 hu, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [map_add, hw0f i hlt, hu0 i hlt, add_zero]
    · rw [map_add, hun]; abel

end DenseMcsp
