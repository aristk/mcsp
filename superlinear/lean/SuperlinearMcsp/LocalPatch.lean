/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LocalChart
import SuperlinearMcsp.GraphFactors

/-!
# Grouped evaluation with a patch at each position

The patch sees a numbered tuple of old half-edges and the incident new
fields. A patch can be tabulated independently of the old factors and
their external data. The sum over its old half-edges is private.
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets
open scoped Classical

variable {V E W A I L M X R : Type} {p g d D k n b m t : ℕ}

abbrev Patch (k d D : ℕ) (R : Type) := (Slot k d → Bits) → (Fin D → Bits) → R

variable (S : Shape V E p d) (w : Width p E)
variable (e : Group p V ≃ Group g W × Fin k)
variable (T : Shape W I g D) (u : Width g I)
variable (P : Group g W → Patch k d D R)
variable [CommSemiring R] [Fintype W] [Fintype I]

def core (x : Cut w) (z : Fields u) :=
  ∏ a, P a (localView S w e x a) (T.panel u a z)

def contract (x : Cut w) := ∑ z : Fields u, core S w e T u P x z

def before (F : Factor p d V R) (a : Group g W) (x : Slot k d → Bits) :=
  ∏ j : Fin k, F (e.symm (a,j)).1 (e.symm (a,j)).2 (fun r ↦ x (j,r))

def transform (F : Factor p d V R) : Factor g D W R := fun i v z ↦
  ∑ y : LocalProduct.Bus (count S w e (i,v)),
    before e F (i,v) (fun s ↦ List.ofFn (y s)) * P (i,v) (fun s ↦ List.ofFn (y s)) z

variable [Fintype V] [Fintype E]

omit [Fintype E] [Fintype I] in
theorem before_product (F : Factor p d V R) (x : Cut w) :
    (∏ a, before e F a (localView S w e x a)) = S.score w F x := by
  let r (a : Group p V) := F a.1 a.2 (S.readCut w x a)
  change _ = ∏ a, r a
  rw [← Equiv.prod_comp e.symm r]
  conv_rhs => rw [Fintype.prod_prod_type]
  rfl

omit [Fintype I] in
theorem private_sum (F : Factor p d V R) (z : Fields u) :
    (∏ a : Group g W, transform S w e P F a.1 a.2 (T.panel u a z)) =
      ∑ x, S.score w F x * core S w e T u P x z := by
  unfold transform
  rw [Fintype.prod_sum]
  symm
  refine Fintype.sum_equiv (allocation S w e) _ _ ?_
  intro x
  rw [← before_product S w e,core,← Finset.prod_mul_distrib]
  rfl

theorem transform_eval (F : Factor p d V R) :
    T.eval u (transform S w e P F) = ∑ x, S.score w F x * contract S w e T u P x := by
  simp only [contract, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro z
  exact (Fintype.prod_prod_type (fun a : Group g W ↦
    transform S w e P F a.1 a.2 (T.panel u a z))).symm.trans (private_sum S w e T u P F z)

end SuperlinearMcsp.LocalChart
