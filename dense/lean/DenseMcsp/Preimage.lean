/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Fibers
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option linter.unusedSectionVars false

/-!
# Preimage of a subspace under a surjective additive map

Used for the "reusing one matrix" step of §4.2 (Lemma 9): the vector `H_zᵀ v` is uniform, so it
lands in a subspace of codimension `d` with probability `2^{-d}`.
-/

namespace DenseMcsp

open Finset

theorem preimage_card_of_surj {G Q : Type*} [AddGroup G] [Fintype G] [AddGroup Q] [Fintype Q]
    [DecidableEq Q] (f : G →+ Q) (hf : Function.Surjective f) (S : Finset Q) :
    (univ.filter fun g : G => f g ∈ S).card * Fintype.card Q = S.card * Fintype.card G := by
  have h1 : (univ.filter fun g : G => f g ∈ S).card =
      ∑ q ∈ S, (univ.filter fun g : G => f g = q).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S)
      (fun g hg => by simpa using hg)]
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hq, h⟩
  have h2 : ∀ q ∈ S, (univ.filter fun g : G => f g = q).card * Fintype.card Q =
      Fintype.card G := fun q _ => fiber_card_of_surj f hf q
  rw [h1, Finset.sum_mul]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]

end DenseMcsp
