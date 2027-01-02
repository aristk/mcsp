/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FactorPins

/-!
# Joining two factor networks through a permuted intermediate row

Only one bit is summed for each intermediate coordinate. The same
permutation is used on the input and output ports of the second network.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet.Net

open Sum
open scoped Classical

variable {X R : Type}

def first (X E : Type) : X ⊕ X → (X ⊕ X) ⊕ (X ⊕ E) :=
  Sum.elim (inl ∘ inl) (inr ∘ inl)

def last (σ : Equiv.Perm X) (E : Type) : (X ⊕ X) ⊕ E → (X ⊕ X) ⊕ (X ⊕ E) :=
  Sum.elim (Sum.elim (inr ∘ inl ∘ σ) (inl ∘ inr ∘ σ)) (inr ∘ inr)

theorem split_last {E A : Type} (σ : Equiv.Perm X) (t : X ⊕ X → A) (s : X ⊕ E → A) :
    Sum.elim t s ∘ last σ E =
      Sum.elim (Sum.elim ((s ∘ inl) ∘ σ) ((t ∘ inr) ∘ σ)) (s ∘ inr) := by
  funext i
  rcases i with (i | i) | i <;> rfl

variable [Fintype X] (D N : Net (X ⊕ X) R) (σ : Equiv.Perm X)

theorem joint_incidence : Conserves (first X N.E) (fun i ↦ (N.cell i).map (last σ N.E)) := by
  intro t s
  simp only [Cell.map_mass, split_last]
  rw [N.incidence, Fintype.sum_sum_type, Fintype.sum_sum_type (Sum.elim _ _),
    Fintype.sum_sum_type t, Fintype.sum_sum_type s]
  simp only [first, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
  have h₁ := Equiv.sum_comp σ (fun i ↦ s (inl i))
  have h₂ := Equiv.sum_comp σ (fun i ↦ t (inr i))
  omega

def joint : Net (X ⊕ X) R :=
  D.attach (first X N.E) (fun i ↦ (N.cell i).map (last σ N.E)) (N.joint_incidence σ)

theorem joint_order : (D.joint N σ).order = N.order + D.order := by rw [joint, attach_order]

theorem joint_width : (D.joint N σ).width = Fintype.card X + N.width + D.width := by
  rw [joint, attach_width, Fintype.card_sum]

variable [CommSemiring R] [DecidableEq X]

theorem joint_eval (x y : X → Bool) :
    (D.joint N σ).eval (Sum.elim x y) =
      ∑ z : X → Bool, D.eval (Sum.elim x z) * N.eval (Sum.elim (z ∘ σ) (y ∘ σ)) := by
  rw [joint, attach_eval]
  let _ : DecidableEq (X ⊕ N.E) := fun _ _ ↦ Classical.propDecidable _
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow X N.E Bool).symm,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  conv => rhs; rw [mul_comm]; lhs; unfold eval
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Cell.map_eval, split_last]
  have he : Sum.elim (Sum.elim x y) (Sum.elim z e) ∘ first X N.E = Sum.elim x z := by
    funext i
    cases i <;> rfl
  change _ * D.eval (Sum.elim (Sum.elim x y) (Sum.elim z e) ∘ first X N.E) = _
  rw [he]
  rfl

end SuperlinearMcsp.FactorNet.Net
