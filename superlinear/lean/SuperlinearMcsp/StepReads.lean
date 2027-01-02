/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.CompareRule
import SuperlinearMcsp.BundleSites
import SuperlinearMcsp.Occupancy

/-!
# Reading the two ends of a mono or diagonal slot
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct LocalChart
open scoped Classical

variable {V E R : Type} {p d n q g t v b D : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

def reads (move : Bool) : Input (Group g V) (Cut w) (groupFactor d) d :=
  fun i x ↦ localView S w (C.grouping u hd a move) x i

theorem slot_location (move : Bool) (x : Word p × E) (i : Fin 2) :
    (chart S (C.grouping u hd a move) (x,i)).1 = C.location u hd a move x i :=
  C.group_location u hd a move _

theorem reads_slot (move : Bool) (x : Word p × E) (i : Fin 2) :
    ∃ t, ∀ y, C.reads u hd a w move (C.location u hd a move x i) y t = List.ofFn (y (x,i)) := by
  refine ⟨(chart S (C.grouping u hd a move) (x,i)).2,?_⟩
  intro y
  rw [← C.slot_location]
  exact at_end S w _ y (x,i)

variable [Fintype V] [Fintype E] [CommSemiring R]

omit [Fintype V] in
theorem mono_piece (move : Bool) :
    Piece (D := D) (optional (compareRule R)) (C.reads u hd a w move)
      (fun z : Mono q d E × Fin 2 ↦ C.location u hd a move (C.monoEdge u hd a z.1) z.2)
      (monoLeg (S.upper h) u hd move) (monoWidth d (C.wires u hd a) w)
      (fun x ↦ ∏ m, agree R w x (C.monoEdge u hd a m)) := by
  refine Piece.compare (R := R) (D := D) (C.reads u hd a w move) (fun z ↦ C.location u hd a move (C.monoEdge u hd a z)) _
    (fun z ↦ w (C.monoEdge u hd a z)) false
    (fun z k x ↦ x (C.monoEdge u hd a z,k)) ?_ ?_ ?_
  · exact fun z k ↦ C.reads_slot u hd a w move _ k
  · intro hm; cases hm
  · exact fun _ z k ↦ ⟨k,C.mono_locations u hd a _ z (C.mono_edge u hd a z) move k⟩

omit [Fintype E] in
theorem diag_piece (move : Bool) :
    Piece (D := D) (optional (compareRule R)) (C.reads u hd a w move)
      (fun z : Diagonal (Group g V) d × Fin 2 ↦ C.location u hd a move (C.diagEdge u hd a z.1) z.2)
      (diagonalLeg ((S.upper h).reduced u))
      (fun z ↦ if move then 0 else diagonalWidth d (C.wires u hd a) w z)
      (fun x ↦ ∏ z, agree R w x (C.diagEdge u hd a z)) := by
  refine Piece.compare (R := R) (D := D) (C.reads u hd a w move) (fun z ↦ C.location u hd a move (C.diagEdge u hd a z)) _
    (fun z ↦ w (C.diagEdge u hd a z)) move
    (fun z k x ↦ x (C.diagEdge u hd a z,k)) ?_ ?_ ?_
  · exact fun z k ↦ C.reads_slot u hd a w move _ k
  · rintro rfl z
    exact C.local_diagonal u hd a _ _ _ _ (C.diag_edge u hd a z)
  · rintro rfl z k
    obtain ⟨hm,hr⟩ := C.mobile_at u hd a _ _ _ _ _ (C.diag_edge u hd a z) false
    by_cases h : k = C.mobile a (C.diagEdge u hd a z)
    · rw [h]; exact ⟨0,hm⟩
    · have h' : k = other (C.mobile a (C.diagEdge u hd a z)) := by unfold other; split <;> omega
      rw [h']; exact ⟨1,hr⟩

end SuperlinearMcsp.RegularNetwork.Shape.Paint
