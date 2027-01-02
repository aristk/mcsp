/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Placement

/-!
# Exact groupFactor of each group after either placement

For one index and one vertex, each of the two colors has half the copies.
Moving just the mobile color permutes the corresponding groups and ports.
This gives a bijection retaining the group of every original position.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router Color ColorCoordinates IndexedColor Energy
open scoped Classical

variable {V E : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}

namespace Paint

def singleIndex {α : Type} [Fintype α] (f : α → Bool) {k : ℕ}
    (hc : ∀ b, fiberCard f b = k) : α ≃ Bool × Fin k :=
  let split : α ≃ Σ b : Bool, Fiber f b :=
    { toFun := fun x ↦ ⟨f x, ⟨x, rfl⟩⟩
      invFun := fun z ↦ z.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨b, ⟨x, he⟩⟩
        subst b
        rfl }
  split.trans (Equiv.sigmaEquivProdOfEquiv
    (fun z ↦ Fintype.equivFinOfCardEq (hc z)))

variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d)

def shade (a : Omega n) (x : Group q V) (ω : Omega n) : Bool :=
  paint (C.c x.2) (C.T x.2) (layer x.1) (a+ω)

theorem shade_count (a : Omega n) (x : Group q V) (b : Bool) :
    fiberCard (C.shade a x) b = 2 * mStar d := by
  have hb : Fair (C.shade a x) := (fair _ _ _).translate (Equiv.addLeft a)
  have ht := fiberCard_total (C.shade a x)
  rw [C.total] at ht
  unfold Fair at hb
  cases b <;> omega

abbrev Shades (d : ℕ) := Bool × Fin (2*mStar d)

def enumerate (a : Omega n) : Group q V × Omega n ≃ Group q V × Shades d where
  toFun x := (x.1,singleIndex _ (C.shade_count a x.1) x.2)
  invFun y := (y.1,(singleIndex _ (C.shade_count a y.1)).symm y.2)
  left_inv := by intro x; simp
  right_inv := by intro y; simp

def travel (G : Shape V E g d) (move : Bool) :
    Equiv.Perm ((Group g V × Fin d) × Shades d) :=
  let f := fun x : (Group g V × Fin d) × Shades d ↦
    (if move && x.2.1 then G.neighbor x.1 else x.1,x.2)
  have hf : Function.Involutive f := by
    rintro ⟨z,b,r⟩
    cases move <;> cases b <;> simp [f]
  ⟨f,f,hf,hf⟩

def localLabels (d : ℕ) : Fin d × Shades d ≃ Fin (groupFactor d) :=
  Fintype.equivFinOfCardEq (by simp [Shades,groupFactor]; ring)

def grouping (a : Omega n) (move : Bool) : Group p V ≃ Group g V × Fin (groupFactor d) :=
  (edgeGrid V h).trans <| (C.enumerate a).trans <|
    (Equiv.prodCongr (position u hd V) (Equiv.refl _)).trans <|
    (travel ((S.upper h).reduced u) move).trans <| (Equiv.prodAssoc _ _ _).trans <|
    Equiv.prodCongr (Equiv.refl _) (localLabels d)

theorem group_location (a : Omega n) (move : Bool) (x : Group p V) :
    (C.grouping u hd a move x).1 = C.place u hd a move x := by
  let loc := position u hd V ((grid h x.1).1,x.2)
  let G := (S.upper h).reduced u
  change (if move && C.color a x.1 x.2 then G.neighbor loc else loc).1 =
    G.relocate move (C.color a x.1 x.2) loc.1 loc.2
  unfold relocate go
  split <;> rfl

include C u hd in
theorem groups_card [Fintype V] (a : Omega n) (move : Bool) :
    Fintype.card (Group p V) = Fintype.card (Group g V) * groupFactor d := by
  rw [Fintype.card_congr (C.grouping u hd a move),Fintype.card_prod,Fintype.card_fin]

include C u hd in
theorem ports_conserved [Fintype V] :
    Fintype.card (Group p V) * d = Fintype.card (Group g V) * nextDegree d := by
  rw [C.groups_card u hd 0 false,Nat.mul_assoc,nextDegree]

end Paint

end SuperlinearMcsp.RegularNetwork.Shape
