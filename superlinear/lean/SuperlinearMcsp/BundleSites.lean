/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ReplaceFactors
import SuperlinearMcsp.StepGraph
import SuperlinearMcsp.LocalPair

/-!
# Physical locations of the data in each separated bundle

The first old end need not be mobile. The orientation below is selected
separately for every lifted wire and is kept for both placements.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct
open scoped Classical

variable {V E R : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}

variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n)

def mobile (e : Word p × E) : Fin 2 := if C.shadeAt a e 0 then 0 else 1

theorem mobile_at (e : Word p × E) (O : Group g V) (i j : Fin d)
    (r : Fin (mStar d)) (he : C.wires u hd a e = .inr (((O,i),j),r)) (move : Bool) :
    C.location u hd a move e (C.mobile a e) =
      (if move then ((S.upper h).reduced u).go O i else O) ∧
    C.location u hd a move e (other (C.mobile a e)) = ((S.upper h).reduced u).go O j := by
  obtain ⟨k,hk,hk',hp⟩ := C.cross_locations u hd a e O i j r he
  have hm : C.mobile a e = k := by
    by_cases hz : k = 0
    · subst k; simp [mobile,hk]
    · rw [show k = 1 by omega] at hk' ⊢
      change C.shadeAt a e 0 = false at hk'
      simp [mobile,hk']
  rw [hm]
  exact hp move

def byType : Word p × E ≃ Separated (Mono q d E) (Group g V) d :=
  splitWireEquiv d (C.wires u hd a)

def monoEdge (m : Mono q d E) := (C.byType u hd a).symm (.inl m)
def diagEdge (z : Diagonal (Group g V) d) := (C.byType u hd a).symm (.inr (.inl z))
def pairEdge (z : PairKey (Group g V) d) (s : Fin 2) (r : Fin (mStar d)) :=
  (C.byType u hd a).symm (.inr (.inr (z,s,r)))

theorem mono_edge (m : Mono q d E) :
    C.wires u hd a (C.monoEdge u hd a m) = .inl m := by
  simp [monoEdge,byType,splitWireEquiv]

theorem diag_edge (z : Diagonal (Group g V) d) :
    C.wires u hd a (C.diagEdge u hd a z) = .inr (((z.1.1,z.1.2),z.1.2),z.2) := by
  simp [diagEdge,byType,splitWireEquiv,separatedToCross]

theorem first_edge (z : PairKey (Group g V) d) (r : Fin (mStar d)) :
    C.wires u hd a (C.pairEdge u hd a z 0 r) = .inr (((z.1,z.2.1.1),z.2.1.2),r) := by
  simp [pairEdge,byType,splitWireEquiv,separatedToCross]

theorem second_edge (z : PairKey (Group g V) d) (r : Fin (mStar d)) :
    C.wires u hd a (C.pairEdge u hd a z 1 r) = .inr (((z.1,z.2.1.2),z.2.1.1),r) := by
  simp [pairEdge,byType,splitWireEquiv,separatedToCross]

variable (w : Width p E)

def atStep (move : Bool) := S.assigned w (C.place u hd a move)

theorem read_end (move : Bool) (O : Group g V) (e : Word p × E) (k : Fin 2)
    (he : C.location u hd a move e k = O) :
    Known (C.atStep u hd a w move) O (fun x ↦ x (e,k)) :=
  fun _ _ hxy ↦ hxy (e,k) he

def atRest (x : Cut w) (e : Word p × E) : PairProtocol.Bits (w e) :=
  x (e,other (C.mobile a e))

def atMobile (x : Cut w) (e : Word p × E) : PairProtocol.Bits (w e) :=
  x (e,C.mobile a e)

theorem orient [CommSemiring R] (x : Cut w) (e : Word p × E) :
    agree R w x e = LocalProduct.check R (C.atRest a w x e) (C.atMobile a w x e) := by
  unfold agree atRest atMobile
  by_cases hk : C.mobile a e = 0
  · rw [hk]
    change LocalProduct.check R (x (e,0)) (x (e,1)) = LocalProduct.check R (x (e,1)) (x (e,0))
    by_cases hz : x (e,0) = x (e,1)
    · rw [hz]
    · simp [LocalProduct.check,hz,Ne.symm hz]
  · rw [show C.mobile a e = 1 by omega]
    rfl

theorem read_rest (move : Bool) (e : Word p × E) (O : Group g V) (i j : Fin d)
    (r : Fin (mStar d)) (he : C.wires u hd a e = .inr (((O,i),j),r)) :
    Known (C.atStep u hd a w move) (((S.upper h).reduced u).go O j)
      (fun x ↦ C.atRest a w x e) :=
  C.read_end u hd a w move _ e _ (C.mobile_at u hd a e O i j r he move).2

theorem read_mobile (move : Bool) (e : Word p × E) (O : Group g V) (i j : Fin d)
    (r : Fin (mStar d)) (he : C.wires u hd a e = .inr (((O,i),j),r)) :
    Known (C.atStep u hd a w move) (if move then ((S.upper h).reduced u).go O i else O)
      (fun x ↦ C.atMobile a w x e) :=
  C.read_end u hd a w move _ e _ (C.mobile_at u hd a e O i j r he move).1

end SuperlinearMcsp.RegularNetwork.Shape.Paint
