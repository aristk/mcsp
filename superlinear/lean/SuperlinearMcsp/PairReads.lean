/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.StepReads
import SuperlinearMcsp.PairRoles
import SuperlinearMcsp.PairBundles

/-!
# Reading the appropriate ends of the two ordered bundles
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct LocalChart
open scoped Classical

variable {V E R : Type} {p d n q g t v b D : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

open PairDesk

def turn (m i : Fin 2) := if i = 0 then other m else m

theorem turn_turn (m i : Fin 2) : turn m (turn m i) = i := by
  rcases show m = 0 ∨ m = 1 by omega with rfl|rfl <;>
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl <;> rfl

variable (z : PairKey (Group g V) d)

def ordered (i : Row d) := C.pairEdge u hd a z i.1 i.2
def flipEnd (i : Leg d) : Leg d :=
  (i.1, turn (C.mobile a (C.ordered u hd a z i.1)) i.2)

theorem flip_twice (i : Leg d) : C.flipEnd u hd a z (C.flipEnd u hd a z i) = i := by
  simp only [flipEnd,turn_turn]

def flips : Leg d ≃ Leg d where
  toFun := C.flipEnd u hd a z
  invFun := C.flipEnd u hd a z
  left_inv := C.flip_twice u hd a z
  right_inv := C.flip_twice u hd a z

def pairAt (move : Bool) (i : Leg d) :=
  C.location u hd a move (C.ordered u hd a z i.1) i.2

def spot (move : Bool) :=
  whereAt move z.1 (((S.upper h).reduced u).go z.1 z.2.1.2)
    (((S.upper h).reduced u).go z.1 z.2.1.1)

theorem pair_at (move : Bool) (i : Leg d) :
    C.pairAt u hd a z move (C.flipEnd u hd a z i) =
      spot (S := S) (h := h) u z move (PairDesk.owner move i) := by
  obtain ⟨⟨s,r⟩,j⟩ := i
  rcases show s = 0 ∨ s = 1 by omega with rfl|rfl
  · obtain ⟨hm,hr⟩ := C.mobile_at u hd a _ _ _ _ r (C.first_edge u hd a z r) move
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact hr
    · cases move <;> exact hm
  · obtain ⟨hm,hr⟩ := C.mobile_at u hd a _ _ _ _ r (C.second_edge u hd a z r) move
    rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
    · exact hr
    · cases move <;> exact hm

def measures (i : Row d) := w (C.ordered u hd a z i)

def fields (x : Cut w) : Bus (old (C.measures u hd a w z)) :=
  fun i ↦ x (C.ordered u hd a z i.1,(C.flipEnd u hd a z i).2)

theorem pair_read (move : Bool) (i : Leg d) :
    ∃ t, ∀ x, C.reads u hd a w move (spot (S := S) (h := h) u z move (PairDesk.owner move i)) x t =
      List.ofFn (C.fields u hd a w z x i) := by
  rw [← C.pair_at u hd a z move i]
  exact C.reads_slot u hd a w move _ _

end SuperlinearMcsp.RegularNetwork.Shape.Paint
