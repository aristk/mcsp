/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.StepPieces
import SuperlinearMcsp.ExplicitPiece

/-!
# Explicit tags for every field in a compression step
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct LocalChart
open scoped Classical

variable {V E R : Type} {p d n q g t v b D : ℕ} {S : Shape V E p d}
  {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d)
  (a : Omega n) (w : Width p E)

variable [Fintype V] [Fintype E] [CommSemiring R]
  (P : PairProtocol R v)

private def oldEndSlot (move : Bool) (x : Word p × E) (i : Fin 2) :
    Slot (groupFactor d) d :=
  (chart S (C.grouping u hd a move) (x,i)).2

omit [Fintype V] [Fintype E] in
private theorem oldEndSlot_reads (move : Bool) (x : Word p × E) (i : Fin 2) (y : Cut w) :
    C.reads u hd a w move (C.location u hd a move x i) y
      (C.oldEndSlot u hd a move x i) = List.ofFn (y (x,i)) := by
  rw [← C.slot_location u hd a move]
  exact at_end S w (C.grouping u hd a move) y (x,i)

private def pairOldSlot (move : Bool) (z : PairKey (Group g V) d) (i : PairDesk.Leg d) :
    Slot (groupFactor d) d :=
  (chart S (C.grouping u hd a move)
    (C.ordered u hd a z i.1, (C.flipEnd u hd a z i).2)).2

omit [Fintype V] [Fintype E] in
private theorem pairOldSlot_reads (move : Bool) (z : PairKey (Group g V) d)
    (i : PairDesk.Leg d) (y : Cut w) :
    C.reads u hd a w move
      (PairDesk.whereAt move z.1 (((S.upper h).reduced u).go z.1 z.2.1.2)
        (((S.upper h).reduced u).go z.1 z.2.1.1) (PairDesk.owner move i)) y
      (C.pairOldSlot u hd a move z i) =
        List.ofFn (C.fields u hd a w z y i) := by
  change C.reads u hd a w move
    (spot (S := S) (h := h) u z move (PairDesk.owner move i)) y
    (C.pairOldSlot u hd a move z i) = List.ofFn (C.fields u hd a w z y i)
  rw [← C.pair_at u hd a z move i]
  change C.reads u hd a w move
    (C.location u hd a move (C.ordered u hd a z i.1) (C.flipEnd u hd a z i).2) y
      (C.pairOldSlot u hd a move z i) = List.ofFn (C.fields u hd a w z y i)
  rw [← C.slot_location u hd a move]
  exact at_end S w (C.grouping u hd a move) y
    (C.ordered u hd a z i.1, (C.flipEnd u hd a z i).2)

private def diagPort (e : Word p × E) (s : Fin 2) :=
  if s = C.mobile a e then (0 : Fin 2) else 1

omit [Fintype V] [Fintype E] in
private theorem diag_open_site (z : Diagonal (Group g V) d) (e : Word p × E) (s : Fin 2)
    (he : C.wires u hd a e = .inr (((z.1.1,z.1.2),z.1.2),z.2)) :
    C.location u hd a false e s =
      diagonalLeg ((S.upper h).reduced u) z (C.diagPort a e s) := by
  have hm := C.mobile_at u hd a e z.1.1 z.1.2 z.1.2 z.2 he false
  by_cases hs : s = C.mobile a e
  · simpa [diagPort, hs, diagonalLeg, between] using hm.1
  · have hs' : s = other (C.mobile a e) := by
      have hother : ∀ s m : Fin 2, s ≠ m → s = other m := by decide
      exact hother s (C.mobile a e) hs
    have hne0 : ∀ m : Fin 2, other m ≠ m := by decide
    have hne := hne0 (C.mobile a e)
    simpa [diagPort, hs, hs', hne, diagonalLeg, between] using hm.2

private def monoExplicit (move : Bool) :
    ExplicitPiece (D := nextDegree d) (optional (compareRule R)) (C.reads u hd a w move)
      (fun z : Mono q d E × Fin 2 ↦
        C.location u hd a move (C.monoEdge u hd a z.1) z.2)
      (monoLeg (S.upper h) u hd move) (monoWidth d (C.wires u hd a) w)
      (fun x ↦ ∏ m, agree R w x (C.monoEdge u hd a m)) := by
  refine compareExplicit (C.reads u hd a w move)
    (fun z k ↦ C.location u hd a move (C.monoEdge u hd a z) k)
    (monoLeg (S.upper h) u hd move) (fun z ↦ w (C.monoEdge u hd a z)) false
    (fun z k x ↦ x (C.monoEdge u hd a z,k))
    (fun z k ↦ C.oldEndSlot u hd a move (C.monoEdge u hd a z) k)
    (fun _ k ↦ k) ?_ ?_ ?_
  · exact fun z k x ↦ C.oldEndSlot_reads u hd a w move (C.monoEdge u hd a z) k x
  · intro hm
    cases hm
  · intro _ z k
    exact C.mono_locations u hd a _ z (C.mono_edge u hd a z) move k

private def diagExplicit (move : Bool) :
    ExplicitPiece (D := nextDegree d) (optional (compareRule R)) (C.reads u hd a w move)
      (fun z : Diagonal (Group g V) d × Fin 2 ↦
        C.location u hd a move (C.diagEdge u hd a z.1) z.2)
      (diagonalLeg ((S.upper h).reduced u))
      (fun z ↦ if move then 0 else diagonalWidth d (C.wires u hd a) w z)
      (fun x ↦ ∏ z, agree R w x (C.diagEdge u hd a z)) := by
  refine compareExplicit (C.reads u hd a w move)
    (fun z k ↦ C.location u hd a move (C.diagEdge u hd a z) k)
    (diagonalLeg ((S.upper h).reduced u))
    (fun z ↦ w (C.diagEdge u hd a z)) move
    (fun z k x ↦ x (C.diagEdge u hd a z,k))
    (fun z k ↦ C.oldEndSlot u hd a move (C.diagEdge u hd a z) k)
    (fun z k ↦ C.diagPort a (C.diagEdge u hd a z) k) ?_ ?_ ?_
  · exact fun z k x ↦ C.oldEndSlot_reads u hd a w move (C.diagEdge u hd a z) k x
  · intro hm
    cases hm
    intro z
    exact C.local_diagonal u hd a _ _ _ _ (C.diag_edge u hd a z)
  · intro hm z k
    cases hm
    exact C.diag_open_site u hd a z (C.diagEdge u hd a z)
      k (C.diag_edge u hd a z)

private def pairExplicit (hd₀ : 4 ≤ d) (he : 2 ∣ d) (hw : ∀ i, w i < 2 ^ b)
    (move high : Bool) (z : PairKey (Group g V) d) :
    ExplicitPiece (D := nextDegree d) (PairDesk.run (b := b) P hd₀ he)
      (C.reads u hd a w move) (C.pairAt u hd a z move)
      (pairSites (S := S) (h := h) u move z)
      (C.pairCost u hd a w he v move high z)
      (C.resultAt u hd a w P z high) := by
  let G := (S.upper h).reduced u
  have hp := PairDesk.explicit (D := nextDegree d) P hd₀ he
    (C.reads u hd a w move) (C.measures u hd a w z)
    (fun i ↦ hw (C.ordered u hd a z i)) move high z.1
    (G.go z.1 z.2.1.2) (G.go z.1 z.2.1.1)
    (C.fields u hd a w z) (C.pairOldSlot u hd a move z)
    (fun i y ↦ C.pairOldSlot_reads u hd a w move z i y)
  refine hp.reindex (C.flips u hd a z) ?_
  intro i
  exact (congrArg (C.pairAt u hd a z move) (C.flip_twice u hd a z i)).symm.trans
    (C.pair_at u hd a z move (C.flipEnd u hd a z i))

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
def explicit_pieces (hd₀ : 4 ≤ d) (he : 2 ∣ d) (hw : ∀ i, w i < 2 ^ b)
    (terms : PairKey (Group g V) d → Bool) (move : Bool) :
    ExplicitPiece (instruction (D := nextDegree d) (b := b) P hd₀ he)
      (C.reads u hd a w move)
      (fun y ↦ (chart S (C.grouping u hd a move) y).1)
      (frame (S.upper h) u hd move).leg
      ((StepData.mk (monoWidth d (C.wires u hd a) w)
          (diagonalWidth d (C.wires u hd a) w)
          (leftWidth d (C.wires u hd a) w) (rightWidth d (C.wires u hd a) w)
          terms v).raw he move)
      (C.choiceValue u hd a w P terms) := by
  let r : LocalChart.Op (groupFactor d) d (nextDegree d) b →
      LocalChart.Patch (groupFactor d) d (nextDegree d) R :=
    instruction (D := nextDegree d) (b := b) P hd₀ he
  have hp0 : ExplicitPiece r (C.reads u hd a w move)
      (fun x : PairKey (Group g V) d × PairDesk.Leg d ↦
        C.pairAt u hd a x.1 move x.2)
      (fun x : PairKey (Group g V) d × Channel d ↦
        pairSites (S := S) (h := h) u move x.1 x.2)
      (fun x ↦ C.pairCost u hd a w he v move (terms x.1) x.1 x.2)
      (fun y ↦ ∏ z, C.resultAt u hd a w P z (terms z) y) := by
    refine ExplicitPiece.family
      (loc₀ := fun z i ↦ C.pairAt u hd a z move i)
      (site₀ := fun z c ↦ pairSites (S := S) (h := h) u move z c)
      (w₀ := fun z c ↦ C.pairCost u hd a w he v move (terms z) z c)
      (f₀ := fun z y ↦ C.resultAt u hd a w P z (terms z) y) ?_
    intro z
    exact (pairExplicit C u hd a w P hd₀ he hw move (terms z) z).map (s := r)
      Sum.inr (fun _ ↦ rfl)
  have hp := hp0
  have hm := (monoExplicit C u hd a w move).map (s := r) Sum.inl (fun _ ↦ rfl)
  have hc := (diagExplicit C u hd a w move).map (s := r) Sum.inl (fun _ ↦ rfl)
  have hall := hm.together (hc.together hp)
  exact hall.reindex (C.anchors u hd a) (C.anchor_position u hd a move)

end SuperlinearMcsp.RegularNetwork.Shape.Paint
