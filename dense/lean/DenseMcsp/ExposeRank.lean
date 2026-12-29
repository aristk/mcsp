/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Reorder
import DenseMcsp.ExposeTree
import DenseMcsp.Affine

set_option linter.unusedSectionVars false

/-!
# Uniqueness of the valuation along a rank (fourth part of `expose`)

A rewrite that reverses gates creates nodes that are not numbered after their arguments. If the
dependencies are acyclic, witnessed by a rank, the valuation is still unique, so the rewritten
structure computes what the original plan computes.
-/

namespace DenseMcsp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Lit.eval_congr_ref {l : Lit} {v w : ℕ → Bool} (h : ∀ i, l.IsRef i → v i = w i) :
    l.eval v = l.eval w := by
  cases l with
  | const b => rfl
  | ref j s => simp only [Lit.eval, h j rfl]

theorem Instr.eval_congr_uses {I : Instr ι} {X : ι → Bool} {v w : ℕ → Bool}
    (h : ∀ i, I.Uses i → v i = w i) : I.eval X v = I.eval X w := by
  cases I with
  | source a => rfl
  | gate op u t =>
    simp only [Instr.eval]
    rw [Lit.eval_congr_ref fun i hi => h i (Or.inl hi),
      Lit.eval_congr_ref fun i hi => h i (Or.inr hi)]
  | priv op u a =>
    simp only [Instr.eval]
    rw [Lit.eval_congr_ref fun i hi => h i hi]
  | lit u =>
    simp only [Instr.eval]
    exact Lit.eval_congr_ref fun i hi => h i hi

/-- Two valuations satisfying the node equations of an acyclic structure agree. -/
theorem holds_unique_rank (Q : Plan ι) (rk : ℕ → ℕ)
    (hacy : ∀ j < Q.len, ∀ i, (Q.node j).Uses i → i < Q.len ∧ rk i < rk j)
    {X : ι → Bool} {v w : ℕ → Bool}
    (hv : ∀ j < Q.len, v j = (Q.node j).eval X v)
    (hw : ∀ j < Q.len, w j = (Q.node j).eval X w) : ∀ j < Q.len, v j = w j := by
  have key : ∀ r, ∀ j < Q.len, rk j = r → v j = w j := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro j hj hr
      rw [hv j hj, hw j hj]
      exact Instr.eval_congr_uses fun i hi =>
        ih (rk i) (by have := (hacy j hj i hi).2; omega) i (hacy j hj i hi).1 rfl
  exact fun j hj => key _ j hj rfl

end DenseMcsp
