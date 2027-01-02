/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PairPieces
import SuperlinearMcsp.StepLabel
import SuperlinearMcsp.StepValue

/-!
# Combining all three kinds of instructions for a given layout
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct LocalChart
open scoped Classical

variable {V E R : Type} {p d n q g t v b D : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

abbrev Anchors (V E : Type) (q g d : ℕ) :=
  Mono q d E × Fin 2 ⊕ Diagonal (Group g V) d × Fin 2 ⊕ PairKey (Group g V) d × PairDesk.Leg d

def anchors : End p E ≃ Anchors V E q g d :=
  (Equiv.prodCongr (C.byType u hd a) (Equiv.refl _)).trans <|
    (Equiv.sumProdDistrib _ _ _).trans <|
      Equiv.sumCongr (Equiv.refl _) <| (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr
        (Equiv.refl _) (Equiv.prodAssoc _ _ _))

def atAnchor (move : Bool) : Anchors V E q g d → Group g V :=
  Sum.elim (fun z ↦ C.location u hd a move (C.monoEdge u hd a z.1) z.2)
    (Sum.elim (fun z ↦ C.location u hd a move (C.diagEdge u hd a z.1) z.2)
      (fun z ↦ C.pairAt u hd a z.1 move z.2))

theorem anchor_position (move : Bool) (x : End p E) :
    (chart S (C.grouping u hd a move) x).1 = C.atAnchor u hd a move (C.anchors u hd a x) := by
  obtain ⟨z,rfl⟩ := (C.anchors u hd a).symm.surjective x
  rw [Equiv.apply_symm_apply]
  rcases z with z|(z|z) <;> exact C.slot_location u hd a move _ _

variable [Fintype V] [Fintype E] [CommSemiring R] (P : PairProtocol R v)

def choiceValue (terms : PairKey (Group g V) d → Bool) (x : Cut w) :=
  (∏ m, agree R w x (C.monoEdge u hd a m)) *
    ((∏ z, agree R w x (C.diagEdge u hd a z)) *
      ∏ z, C.resultAt u hd a w P z (terms z) x)

theorem choice_sum (x : Cut w) :
    (∑ terms, C.choiceValue u hd a w P terms x) = ∏ e, agree R w x e := by
  unfold choiceValue
  rw [← Finset.mul_sum,← Finset.mul_sum,
    ← Fintype.prod_sum (fun z k ↦ C.resultAt u hd a w P z k x),
    C.split_agree u hd a w x]
  simp only [C.agree_pair u hd a w P]

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
theorem pieces (hd₀ : 4 ≤ d) (he : 2 ∣ d) (hw : ∀ i, w i < 2 ^ b)
    (terms : PairKey (Group g V) d → Bool) (move : Bool) :
    Piece (instruction (D := nextDegree d) (b := b) P hd₀ he)
      (C.reads u hd a w move) (fun y ↦ (chart S (C.grouping u hd a move) y).1)
      (frame (S.upper h) u hd move).leg
      ((StepData.mk (monoWidth d (C.wires u hd a) w)
          (diagonalWidth d (C.wires u hd a) w)
          (leftWidth d (C.wires u hd a) w) (rightWidth d (C.wires u hd a) w)
          terms v).raw he move) (C.choiceValue u hd a w P terms) := by
  let r := instruction (k := groupFactor d) (D := nextDegree d) (b := b) P hd₀ he
  have hp := Piece.family (C.pairAt u hd a · move)
    (pairSites (S := S) (h := h) u move)
    (fun z ↦ C.pairCost u hd a w he v move (terms z) z)
    (fun z ↦ C.resultAt u hd a w P z (terms z)) (fun z ↦
      (C.pair_piece u hd a w P z hd₀ he hw move (terms z)).map (s := r) Sum.inr (fun _ ↦ rfl))
  have hm := (C.mono_piece u hd a w (R := R) move).map (s := r) Sum.inl (fun _ ↦ rfl)
  have hc := (C.diag_piece u hd a w (R := R) move).map (s := r) Sum.inl (fun _ ↦ rfl)
  exact (hm.together (hc.together hp)).reindex (C.anchors u hd a) (C.anchor_position u hd a move)

end SuperlinearMcsp.RegularNetwork.Shape.Paint
