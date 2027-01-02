/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Incidence
import SuperlinearMcsp.ShiftLeg

/-!
# Lifting a block to copies connected by XOR shifts

Each message uses one outgoing and one incoming external port of the
block. A zero mask closes the two ports inside the copy. The incidence
count treats them as distinct even at the same vertex.
-/

noncomputable section

namespace SuperlinearMcsp.XorNetwork

open Router FactorNet
open ShiftLeg (xor)
open scoped Classical

variable {X M E R : Type} {ℓ : ℕ}

abbrev Interface (X M : Type) := X ⊕ M ⊕ M

def flip (d : Word ℓ) : Equiv.Perm (Word ℓ) where
  toFun i := xor i d
  invFun i := xor i d
  left_inv _ := ShiftLeg.cancel _ _
  right_inv _ := ShiftLeg.cancel _ _

def pins (d : M → Word ℓ) (i : Word ℓ) :
    Interface X M ⊕ E → (Word ℓ × X) ⊕ ((Word ℓ × M) ⊕ (Word ℓ × E))
  | .inl (.inl x) => .inl (i,x)
  | .inl (.inr (.inl m)) => .inr (.inl (i,m))
  | .inl (.inr (.inr m)) => .inr (.inl (xor i (d m),m))
  | .inr e => .inr (.inr (i,e))

def panel {B : Type} (d : M → Word ℓ) (i : Word ℓ)
    (x : Word ℓ × X → B) (z : Word ℓ × M → B) : Interface X M → B :=
  Sum.elim (fun a ↦ x (i,a)) (Sum.elim (fun m ↦ z (i,m)) (fun m ↦ z (xor i (d m),m)))

theorem pins_pull {B : Type} (d : M → Word ℓ) (i : Word ℓ)
    (x : Word ℓ × X → B) (h : (Word ℓ × M) ⊕ (Word ℓ × E) → B) :
    Sum.elim x h ∘ pins d i = Sum.elim (panel d i x (h ∘ Sum.inl))
      (fun e ↦ h (.inr (i,e))) := by
  funext u
  rcases u with (a|m|m)|e <;> rfl

variable [Fintype X] [Fintype M] (d : M → Word ℓ)
  (D : Net (Interface X M) R)

theorem panel_mass (x : Word ℓ × X → ℕ) (z : Word ℓ × M → ℕ) :
    (∑ i, ∑ k, panel d i x z k) = (∑ k, x k) + 2 * ∑ k, z k := by
  have he : (∑ i, ∑ m, z (xor i (d m),m)) = ∑ i, ∑ m, z (i,m) := by
    rw [Finset.sum_comm,Finset.sum_comm (f := fun i m ↦ z (i,m))]
    exact Fintype.sum_congr _ _ fun m ↦ Equiv.sum_comp (flip (d m)) (fun i ↦ z (i,m))
  simp only [panel,Interface,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_prod_type,Finset.sum_add_distrib,he,two_mul]

def lift : Net (Word ℓ × X) R where
  V := Word ℓ × D.V
  E := (Word ℓ × M) ⊕ (Word ℓ × D.E)
  cell u := (D.cell u.2).map (pins d u.1)
  incidence := by
    intro g h
    rw [Fintype.sum_prod_type,Fintype.sum_sum_type h]
    simp only [Cell.map_mass,pins_pull,D.incidence,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [panel_mass]
    simp only [Function.comp_apply,Fintype.sum_prod_type,mul_add,add_assoc]

theorem order : (lift d D).order = 2^ℓ * D.order := by
  change Fintype.card (Word ℓ × D.V) = _
  rw [Fintype.card_prod,Fintype.card_fin]

theorem width : (lift d D).width = 2^ℓ * (Fintype.card M + D.width) := by
  change Fintype.card ((Word ℓ × M) ⊕ (Word ℓ × D.E)) = _
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,mul_add]

variable [CommSemiring R]

def contract (f : (Interface X M → Bool) → R) (x : Word ℓ × X → Bool) :=
  ∑ z : Word ℓ × M → Bool, ∏ i, f (panel d i x z)

theorem eval (x : Word ℓ × X → Bool) :
    (lift d D).eval x = contract d D.eval x := by
  unfold contract Net.eval lift
  dsimp only
  let _ : DecidableEq ((Word ℓ × M) ⊕ (Word ℓ × D.E)) := fun _ _ ↦ Classical.propDecidable _
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Word ℓ × M) (Word ℓ × D.E) Bool).symm,
    Fintype.sum_prod_type]
  apply Fintype.sum_congr
  intro z
  rw [← Equiv.sum_comp (Equiv.curry (Word ℓ) D.E Bool).symm, Fintype.prod_sum]
  apply Fintype.sum_congr
  intro y
  rw [Fintype.prod_prod_type]
  apply Fintype.prod_congr
  intro i
  apply Fintype.prod_congr
  intro j
  rw [Cell.map_eval,pins_pull]
  rfl

end SuperlinearMcsp.XorNetwork
