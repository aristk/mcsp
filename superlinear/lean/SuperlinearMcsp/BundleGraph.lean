/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PortPadding
import SuperlinearMcsp.Bundles

/-!
# An exact regular graph of the initial bundles

The shape and the lengths of its wires are fixed before the input.
Each local factor reads the external data at its own block addresses.
Padding costs no additional guesses or shared bits.
-/

noncomputable section

namespace SuperlinearMcsp.BundleGraph

open Router ShiftLeg FactorNet XorNetwork Bundles RegularNetwork
open scoped Classical

variable {V X E M R : Type} {ℓ p w n d : ℕ}

def length (w : ℕ) : Width p ((M ⊕ E) ⊕ Fin n)
  | (_,.inl _) => 2^w
  | (_,.inr _) => 0

def fill (n : ℕ) : Assignment p w M E ≃ Fields (length (n := n) (p := p) (M := M) (E := E) w) where
  toFun z
    | (i,.inl e) => z (i,e)
    | (_,.inr _) => Fin.elim0
  invFun z := fun a ↦ z (a.1,.inl a.2)
  left_inv := fun _ ↦ rfl
  right_inv := by
    intro z
    funext a
    rcases a with ⟨i,e|t⟩
    · rfl
    · exact funext fun j ↦ Fin.elim0 j

theorem length_sum [Fintype M] [Fintype E] :
    (∑ e : Word p × ((M ⊕ E) ⊕ Fin n), length w e) =
      2^p * ((Fintype.card M + Fintype.card E) * 2^w) := by
  simp [Fintype.sum_prod_type,Fintype.sum_sum_type,length,add_mul,mul_add]

variable (h : ℓ = p+w) (f : M → Word ℓ)

def shape (t : ((M ⊕ E) ⊕ Fin n) × Fin 2 ≃ V × Fin d) :
    Shape V ((M ⊕ E) ⊕ Fin n) p d where
  port := t
  shift := Sum.elim (fun e ↦ (mask h f e).1) (fun _ ↦ 0)

def bit (x : Word ℓ × X → Bool) (i : Word p) (j : Word w) (s : WordRead.Bits) :
    BundleEnds.End X M E → Bool
  | .inl a => x (BundleIndex.join h (i,j),a)
  | .inr (e,k) => s.getD (digit h f j e k).val false

variable [Fintype X] [Fintype M] (D : Net (Interface X M) R)
  (hd : 3 ≤ d) (x : Word ℓ × X → Bool)

def factor [CommSemiring R] : Factor p d D.V R :=
  fun i v y ↦ ∏ j : Word w, (D.cell v).factor (fun k ↦
    bit h f x i j (y (k.castLE ((D.cell v).degree.trans hd))) (BundleEnds.index D ⟨v,k⟩))

variable (t : PortPadding.Ports (d := d) D n) (ht : PortPadding.Agrees D hd t)

include ht in
theorem read (z : Assignment p w M D.E) (i : Word p) (v : D.V)
    (j : Word w) (k : Fin (D.cell v).size) :
    bit h f x i j ((shape h f t).inputs (fun a ↦ List.ofFn (fill n z a))
      i v (k.castLE ((D.cell v).degree.trans hd))) (BundleEnds.index D ⟨v,k⟩) =
      atEnd h f x z i j (BundleEnds.index D ⟨v,k⟩) := by
  cases he : BundleEnds.index D ⟨v,k⟩ with
  | inl a => rfl
  | inr u =>
    obtain ⟨e,b⟩ := u
    have hu := PortPadding.at_port D hd ht v k e b he
    have heq : (shape h f t).edge i v (k.castLE ((D.cell v).degree.trans hd)) =
        (source h f i e b,Sum.inl e) := by
      have hh := (shape h f t).edge_at i (.inl e) b
      rw [show (shape h f t).port (.inl e,b) = _ from hu] at hh
      exact hh
    let y (a : Word p × ((M ⊕ D.E) ⊕ Fin n)) := List.ofFn (fill n z a)
    change (y ((shape h f t).edge i v (k.castLE _))).getD (digit h f j e b).val false = _
    rw [heq]
    change (List.ofFn (z (source h f i e b,e))).getD (digit h f j e b).val false = _
    simp [atEnd,List.getD_eq_getElem?_getD,(digit h f j e b).isLt]

include ht in
theorem eval [CommSemiring R] :
    (lift f D).eval x = (shape h f t).eval (length w) (factor h f D hd x) := by
  rw [Bundles.eval h f D x,Shape.eval]
  let _ : DecidableEq ((M ⊕ D.E) ⊕ Fin n) := fun _ _ ↦ Classical.propDecidable _
  apply Fintype.sum_equiv (fill n)
  intro z
  refine Fintype.prod_congr _ _ fun i ↦ Fintype.prod_congr _ _ fun v ↦ ?_
  unfold value factor
  exact Fintype.prod_congr _ _ fun j ↦ congrArg (D.cell v).factor
    (funext fun k ↦ (read h f D hd x t ht z i v j k).symm)

end SuperlinearMcsp.BundleGraph
