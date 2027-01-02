/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleSites

/-!
# The two ordered bundles at each unordered pair of directions

Each bundle has two words, a stationary word and a mobile word. Both
use the same indexing of the bits, irrespective of how many original
fields in the bundle have width zero.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct
open scoped Classical

variable {V E R : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

def pairWidths (z : PairKey (Group g V) d) (s : Fin 2) : Fin (mStar d) → ℕ :=
  pairSlotWidth d (C.wires u hd a) w z s

def lengthAt (z : PairKey (Group g V) d) (s : Fin 2) :=
  widthSum (C.pairWidths u hd a w z s)

def fixedWord (z : PairKey (Group g V) d) (s : Fin 2) (x : Cut w) :
    PairProtocol.Bits (C.lengthAt u hd a w z s) :=
  flatten (C.pairWidths u hd a w z s) (fun r ↦ C.atRest a w x (C.pairEdge u hd a z s r))

def movingWord (z : PairKey (Group g V) d) (s : Fin 2) (x : Cut w) :
    PairProtocol.Bits (C.lengthAt u hd a w z s) :=
  flatten (C.pairWidths u hd a w z s) (fun r ↦ C.atMobile a w x (C.pairEdge u hd a z s r))

theorem fixed_known (move : Bool) (z : PairKey (Group g V) d) (s : Fin 2) (i j : Fin d)
    (he : ∀ r, C.wires u hd a (C.pairEdge u hd a z s r) = .inr (((z.1,i),j),r)) :
    Known (C.atStep u hd a w move) (((S.upper h).reduced u).go z.1 j)
      (C.fixedWord u hd a w z s) := by
  intro x y heq
  apply congrArg (flatten (C.pairWidths u hd a w z s))
  funext r
  exact C.read_rest u hd a w move _ z.1 i j r (he r) x y heq

theorem moving_known (move : Bool) (z : PairKey (Group g V) d) (s : Fin 2) (i j : Fin d)
    (he : ∀ r, C.wires u hd a (C.pairEdge u hd a z s r) = .inr (((z.1,i),j),r)) :
    Known (C.atStep u hd a w move) (if move then ((S.upper h).reduced u).go z.1 i else z.1)
      (C.movingWord u hd a w z s) := by
  intro x y heq
  apply congrArg (flatten (C.pairWidths u hd a w z s))
  funext r
  exact C.read_mobile u hd a w move _ z.1 i j r (he r) x y heq

theorem bundle_agree [CommSemiring R] (z : PairKey (Group g V) d) (s : Fin 2)
    (x : Cut w) :
    (∏ r, agree R w x (C.pairEdge u hd a z s r)) =
      LocalProduct.check R (C.fixedWord u hd a w z s x) (C.movingWord u hd a w z s x) := by
  simp only [C.orient a w]
  exact check_flat (C.pairWidths u hd a w z s)
    (fun r ↦ C.atRest a w x (C.pairEdge u hd a z s r))
    (fun r ↦ C.atMobile a w x (C.pairEdge u hd a z s r))

def pairCost (he : 2 ∣ d) (v : ℕ) (move high : Bool) (z : PairKey (Group g V) d) :=
  channelWidth he move high (C.lengthAt u hd a w z 0) (C.lengthAt u hd a w z 1) v

def pairSites (move : Bool) (z : PairKey (Group g V) d) (c : Channel d) :=
  pairLeg ((S.upper h).reduced u) move (z,c)

variable [Fintype V] [CommSemiring R] {v : ℕ}

theorem pair_local (hd₀ : 4 ≤ d) (he : 2 ∣ d) (protocol : PairProtocol R v)
    (z : PairKey (Group g V) d) :
    ∃ f : Bool → Cut w → R,
      (∀ x, (∑ high, f high x) = ∏ sr : Fin 2 × Fin (mStar d),
        agree R w x (C.pairEdge u hd a z sr.1 sr.2)) ∧
      ∀ move high, Routes (C.atStep u hd a w move) (pairSites (S := S) (h := h) u move z)
        (C.pairCost u hd a w he v move high z) (f high) := by
  obtain ⟨term,hs,hstay,hmove⟩ :=
    protocol (C.lengthAt u hd a w z 0) (C.lengthAt u hd a w z 1)
  let X := C.fixedWord u hd a w z 0
  let Y := C.fixedWord u hd a w z 1
  let Z := C.movingWord u hd a w z 0
  let T := C.movingWord u hd a w z 1
  refine ⟨fun b x ↦ term b (X x) (Y x) (Z x) (T x),?_,?_⟩
  · intro x
    rw [Fintype.sum_bool,hs,Fintype.prod_prod_type,Fin.prod_univ_two]
    simp only [C.bundle_agree u hd a w]
    by_cases h₁ : X x = Z x <;> by_cases h₂ : Y x = T x <;>
      simp only [X,Y,Z,T] at * <;> simp [LocalProduct.check,h₁,h₂]
  · intro move high
    have hx := C.fixed_known u hd a w move z 0 _ _ (C.first_edge u hd a z)
    have hy := C.fixed_known u hd a w move z 1 _ _ (C.second_edge u hd a z)
    have hz := C.moving_known u hd a w move z 0 _ _ (C.first_edge u hd a z)
    have ht := C.moving_known u hd a w move z 1 _ _ (C.second_edge u hd a z)
    cases move
    · exact stayContract hd₀ he (hstay high) hx hy hz ht
    · exact moveContract hd₀ he (hmove high) z.1 hx hy hz ht

end SuperlinearMcsp.RegularNetwork.Shape.Paint
