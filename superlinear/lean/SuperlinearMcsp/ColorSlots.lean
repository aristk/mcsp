/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphColor

/-!
# Numbering the copies of a base edge by colors

The four fibers over a fixed upper index have equal size. The two
monochromatic types are indexed by their common color. For the other
two types we retain the end number of the unique mobile position.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Color ColorCoordinates Energy
open scoped Classical

variable {V E : Type} {p d n q : ℕ} {S : Shape V E p d} {h : p = q + samples n}

def typeOf : Bool × Bool ≃ Bool ⊕ Fin 2 where
  toFun
    | (false,false) => .inl false
    | (true,true) => .inl true
    | (true,false) => .inr 0
    | (false,true) => .inr 1
  invFun
    | .inl b => (b,b)
    | .inr k => if k = 0 then (true,false) else (false,true)
  left_inv := by
    rintro ⟨b,c⟩
    cases b <;> cases c <;> rfl
  right_inv := by
    rintro (b|k)
    · cases b <;> rfl
    · revert k
      decide

theorem type_cross (b c : Bool) :
    (typeOf (b,c)).isRight = Bool.xor b c := by
  cases b <;> cases c <;> rfl

theorem type_same (b : Bool) : typeOf.symm (.inl b) = (b,b) := rfl

theorem type_mobile (k : Fin 2) :
    typeOf.symm (.inr k) = (decide (k=0),decide (k=1)) := by
  revert k
  decide

def pairIndex {α : Type} [Fintype α] (f g : α → Bool) {k : ℕ}
    (hc : ∀ b c, pairCard f g b c = k) : α ≃ (Bool × Bool) × Fin k :=
  let split : α ≃ Σ z : Bool × Bool, PairFiber f g z.1 z.2 :=
    { toFun := fun x ↦ ⟨(f x,g x),⟨x,rfl,rfl⟩⟩
      invFun := fun z ↦ z.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨b,c⟩,⟨x,hb,hc'⟩⟩
        change f x = b at hb
        change g x = c at hc'
        subst b c
        rfl }
  split.trans (Equiv.sigmaEquivProdOfEquiv
    (fun z ↦ Fintype.equivFinOfCardEq (hc z.1 z.2)))

theorem pairIndex_fst {α : Type} [Fintype α] (f g : α → Bool) {k : ℕ}
    (hc : ∀ b c, pairCard f g b c = k) (x : α) :
    (pairIndex f g hc x).1 = (f x,g x) := rfl

variable (C : S.Paint h)

def number (a : Omega n) (i : Word q) (e : E) :
    Omega n ≃ (Bool ⊕ Fin 2) × Fin (mStar d) :=
  (pairIndex _ _ (C.exact_count a i e)).trans
    (Equiv.prodCongr typeOf (Equiv.refl _))

theorem number_at (a : Omega n) (i : Word q) (e : E) (ω : Omega n) :
    (C.number a i e ω).1 = typeOf (C.left a i e ω, C.right a i e ω) := rfl

theorem at_number (a : Omega n) (i : Word q) (e : E)
    (k : Bool ⊕ Fin 2) (r : Fin (mStar d)) :
    let ω := (C.number a i e).symm (k,r)
    (C.left a i e ω,C.right a i e ω) = typeOf.symm k := by
  apply typeOf.injective
  simp only [← number_at,Equiv.apply_symm_apply]

def edgeGrid (E : Type) (h : p = q + samples n) :
    Word p × E ≃ (Word q × E) × Omega n where
  toFun x := (((grid h x.1).1,x.2),(grid h x.1).2)
  invFun u := ((grid h).symm (u.1.1,u.2),u.1.2)
  left_inv := by intro x; simp
  right_inv := by intro u; simp

def slots (a : Omega n) :
    Word p × E ≃ ((Word q × E) × (Bool ⊕ Fin 2)) × Fin (mStar d) :=
  (edgeGrid E h).trans {
    toFun := fun u ↦ ((u.1,(C.number a u.1.1 u.1.2 u.2).1),
      (C.number a u.1.1 u.1.2 u.2).2)
    invFun := fun x ↦ (x.1.1,(C.number a x.1.1.1 x.1.1.2).symm (x.1.2,x.2))
    left_inv := by intro x; simp
    right_inv := by intro x; simp
  }

theorem slots_type (a : Omega n) (x : Word p × E) :
    (C.slots a x).1.2 = typeOf (C.color a x.1 (S.endpoint x.2 0),
      C.color a (ShiftLeg.xor x.1 (S.shift x.2)) (S.endpoint x.2 1)) := by
  rw [C.left_at,C.right_at]
  rfl

theorem slots_base (a : Omega n) (x : Word p × E) :
    (C.slots a x).1.1 = ((grid h x.1).1,x.2) := rfl

theorem slots_mixed (a : Omega n) (x : Word p × E) :
    (C.slots a x).1.2.isRight = C.mixed a x := by
  rw [slots_type,type_cross]
  rfl

end SuperlinearMcsp.RegularNetwork.Shape.Paint
