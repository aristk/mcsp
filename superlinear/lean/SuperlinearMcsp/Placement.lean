/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WireGroups

/-!
# Where the original positions go in each placement

All ports at the same old position travel together. A monochromatic
wire's locations use only its label in the new layout. At a crossing
the stationary position is in the group at direction j. The mobile
position goes to direction i. For i = j this gives a local equality.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router Color ColorCoordinates Energy GlobalDecompose
open scoped Classical

variable {V E : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}

def relocate (G : Shape V E g d) (move b : Bool) (O : Group g V) (i : Fin d) : Group g V :=
  if move && b then G.go O i else O

namespace Paint

variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d)

def place (a : Omega n) (move : Bool) (x : Group p V) : Group g V :=
  let loc := position u hd V ((grid h x.1).1,x.2)
  ((S.upper h).reduced u).relocate move (C.color a x.1 x.2) loc.1 loc.2

def shadeAt (a : Omega n) (x : Word p × E) (k : Fin 2) : Bool :=
  C.color a (S.side x.1 x.2 k) (S.endpoint x.2 k)

def location (a : Omega n) (move : Bool) (x : Word p × E) (k : Fin 2) :=
  C.place u hd a move (S.homeOf x k)

theorem shade_slot (a : Omega n) (x : Word p × E) :
    (C.shadeAt a x 0,C.shadeAt a x 1) = typeOf.symm (C.slots a x).1.2 := by
  rw [slots_type,Equiv.symm_apply_apply]
  rfl

theorem shades_mono (a : Omega n) (x : Word p × E) (b : Bool)
    (hx : (C.slots a x).1.2 = .inl b) (k : Fin 2) :
    C.shadeAt a x k = b := by
  have hc := C.shade_slot a x
  rw [hx,type_same] at hc
  by_cases hk : k = 0
  · rw [hk]
    exact (congrArg Prod.fst hc)
  · rw [show k = 1 by omega]
    exact (congrArg Prod.snd hc)

theorem shades_cross (a : Omega n) (x : Word p × E) (k : Fin 2)
    (hx : (C.slots a x).1.2 = .inr k) :
    C.shadeAt a x k = true ∧ C.shadeAt a x (other k) = false := by
  have hc := C.shade_slot a x
  rw [hx,type_mobile] at hc
  by_cases hk : k = 0
  · rw [hk] at hc ⊢
    exact ⟨congrArg Prod.fst hc,congrArg Prod.snd hc⟩
  · rw [show k = 1 by omega] at hc ⊢
    exact ⟨congrArg Prod.snd hc,congrArg Prod.fst hc⟩

theorem grid_side (S : Shape V E p d) (h : p = q + samples n)
    (x : Word p × E) (k : Fin 2) :
    (grid h (S.side x.1 x.2 k)).1 = (S.upper h).side (grid h x.1).1 x.2 k := by
  by_cases hk : k = 0 <;> simp [side,hk,grid_xor,upper]

theorem located (a : Omega n) (move : Bool) (x : Word p × E) (k : Fin 2) :
    C.location u hd a move x k =
      let z := (S.upper h).portNumber u hd (((grid h x.1).1,x.2),k)
      ((S.upper h).reduced u).relocate move (C.shadeAt a x k) z.1.1 z.1.2 := by
  change ((S.upper h).reduced u).relocate move (C.shadeAt a x k)
    (position u hd V ((grid h (S.side x.1 x.2 k)).1,S.endpoint x.2 k)).1
    (position u hd V ((grid h (S.side x.1 x.2 k)).1,S.endpoint x.2 k)).2 = _
  rw [grid_side]
  rfl

def monoLocation (S : Shape V E p d) (h : p = q + samples n)
    (u : q = g + t) (hd : 2^t = d) (move : Bool) (y : Mono q d E) (k : Fin 2) :=
  let z := (S.upper h).portNumber u hd (y.1.1,k)
  ((S.upper h).reduced u).relocate move y.1.2 z.1.1 z.1.2

theorem mono_locations (a : Omega n) (x : Word p × E) (y : Mono q d E)
    (he : C.wires u hd a x = .inl y) (move : Bool) (k : Fin 2) :
    C.location u hd a move x k = monoLocation S h u hd move y k := by
  obtain ⟨⟨y,b⟩,r⟩ := y
  have hy := C.mono_slot u hd a x y b r he
  have hz : ((grid h x.1).1,x.2) = y := congrArg Prod.fst hy
  rw [C.located, C.shades_mono _ _ b (congrArg Prod.snd hy),hz]
  rfl

theorem cross_locations (a : Omega n) (x : Word p × E) (O : Group g V)
    (i j : Fin d) (r : Fin (mStar d)) (he : C.wires u hd a x = .inr (((O,i),j),r)) :
    ∃ k, C.shadeAt a x k = true ∧ C.shadeAt a x (other k) = false ∧
      ∀ move, C.location u hd a move x k =
          (if move then ((S.upper h).reduced u).go O i else O) ∧
        C.location u hd a move x (other k) = ((S.upper h).reduced u).go O j := by
  obtain ⟨k,hk,hz⟩ := C.cross_slot u hd a x _ he
  obtain ⟨h₁,h₀⟩ := C.shades_cross a x k hk
  refine ⟨k,h₁,h₀,fun move ↦ ⟨?_,?_⟩⟩
  · rw [located,hz,h₁]
    cases move <;> rfl
  · rw [located,h₀]
    simp only [relocate,Bool.and_false,Bool.false_eq_true,ite_false,port_number_other,hz]

theorem local_diagonal (a : Omega n) (x : Word p × E) (O : Group g V)
    (i : Fin d) (r : Fin (mStar d)) (he : C.wires u hd a x = .inr (((O,i),i),r)) :
    C.location u hd a true x 0 = C.location u hd a true x 1 := by
  obtain ⟨k,_,_,hp⟩ := C.cross_locations u hd a x O i i r he
  have hh := (hp true).1.trans (hp true).2.symm
  by_cases hk : k = 0
  · rw [hk] at hh
    exact hh
  · rw [show k = 1 by omega] at hh
    exact hh.symm

end Paint

end SuperlinearMcsp.RegularNetwork.Shape
