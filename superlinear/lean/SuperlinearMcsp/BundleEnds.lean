/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import SuperlinearMcsp.XorNetwork

/-!
# Numbering the two ends of each wire in a repeated block

An inter-block wire uses the two separate message ports. The two
ends of a wire internal to the block are enumerated by its incidence
fiber. This convention applies unchanged when the wire is a loop.
-/

noncomputable section

namespace SuperlinearMcsp.BundleEnds

open XorNetwork FactorNet
open scoped Classical

variable {X M E R : Type}

abbrev End (X M E : Type) := X ⊕ ((M ⊕ E) × Fin 2)

def label : End X M E → Interface X M ⊕ E
  | .inl x => .inl (.inl x)
  | .inr (.inl m,k) =>
    .inl (.inr (if k = 0 then .inl m else .inr m))
  | .inr (.inr e,_) => .inr e

variable [Fintype X] [Fintype M] (D : Net (Interface X M) R)

def number : (a : Interface X M ⊕ D.E) → D.Ends a → End X M D.E
  | .inl (.inl x), _ => .inl x
  | .inl (.inr (.inl m)), _ => .inr (.inl m,0)
  | .inl (.inr (.inr m)), _ => .inr (.inl m,1)
  | .inr e, u => .inr (.inr e,D.edgePorts e u)

def select : (u : End X M D.E) → D.Ends (label u)
  | .inl x => (D.inputPort (.inl x)).symm 0
  | .inr (.inl m,k) => (D.inputPort (.inr (if k = 0 then .inl m else .inr m))).symm 0
  | .inr (.inr e,k) => (D.edgePorts e).symm k

def fiber : (Σ a, D.Ends a) ≃ End X M D.E where
  toFun u := number D u.1 u.2
  invFun u := ⟨label u,select D u⟩
  left_inv := by
    rintro ⟨(x|m|m)|e,u⟩
    · exact congrArg (Sigma.mk _) ((D.inputPort _).injective (Subsingleton.elim _ _))
    · exact congrArg (Sigma.mk _) ((D.inputPort _).injective (Subsingleton.elim _ _))
    · exact congrArg (Sigma.mk _) ((D.inputPort _).injective (Subsingleton.elim _ _))
    · exact congrArg (Sigma.mk _) ((D.edgePorts e).symm_apply_apply u)
  right_inv := by
    rintro (x|⟨m|e,k⟩)
    · rfl
    · have h : k = 0 ∨ k = 1 := by omega
      rcases h with rfl|rfl <;> rfl
    · exact congrArg (fun t ↦ Sum.inr (Sum.inr e,t)) ((D.edgePorts e).apply_symm_apply k)

def index : D.Port ≃ End X M D.E :=
  (Equiv.sigmaFiberEquiv D.label).symm.trans (fiber D)

theorem index_label (u : D.Port) : label (index D u) = D.label u := by
  obtain ⟨v,rfl⟩ := (index D).symm.surjective u
  rw [Equiv.apply_symm_apply]
  exact (select D v).property.symm

theorem count : Fintype.card X + 2 * (Fintype.card M + D.width) ≤ 3 * D.order := by
  calc
    _ = Fintype.card D.Port := by
      rw [Fintype.card_congr (index D)]
      simp [Net.width,End,mul_comm]
    _ ≤ 3 * D.order := by
      rw [Fintype.card_sigma]
      simpa [Net.order,mul_comm] using Finset.sum_le_sum
        (s := Finset.univ) (fun (v : D.V) _ ↦ (D.cell v).degree)

end SuperlinearMcsp.BundleEnds
