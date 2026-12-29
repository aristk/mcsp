/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.unusedSectionVars false

/-!
# Fibers of a surjective homomorphism

Once the coefficient blocks span the target, every right-hand side `b` has exactly
`|G| / |Q|` preimages. This is the count `2^{Bt-q}` of §5.3.
-/

namespace DenseMcsp

open Finset

theorem fiber_card_of_surj {G Q : Type*} [AddGroup G] [Fintype G] [AddGroup Q] [Fintype Q]
    [DecidableEq Q] (f : G →+ Q) (hf : Function.Surjective f) (b : Q) :
    (univ.filter fun g : G => f g = b).card * Fintype.card Q = Fintype.card G := by
  have hsum : Fintype.card G = ∑ q : Q, (univ.filter fun g : G => f g = q).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
      (fun _ _ => mem_univ _)]
  have hconst : ∀ q : Q, (univ.filter fun g : G => f g = q).card =
      (univ.filter fun g : G => f g = b).card := fun q =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf q |>.imp fun _ h => h) (hf b |>.imp fun _ h => h)
  rw [hsum]
  simp [hconst, Finset.sum_const, mul_comm]

end DenseMcsp
