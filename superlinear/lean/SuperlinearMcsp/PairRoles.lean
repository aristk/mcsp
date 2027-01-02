/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PairDesk
import SuperlinearMcsp.PanelInstall

/-!
# Three instructions occupy distinct old slots even if their positions coincide
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

namespace PairDesk

open Energy GlobalPrice RegularNetwork.Shape.Paint
variable {v : ℕ}

def whereAt (move : Bool) (O X Y : A) (b : Fin 3) : A :=
  if b = 0 then X else if b = 1 then Y else if move then Y else O

def head (hd : 4 ≤ d) : Fin (mStar d) := ⟨0,by unfold mStar; have : 0 < d := (by omega); positivity⟩

def start (hd : 4 ≤ d) (r : Fin 3) : Leg d :=
  ((if r = 1 then 1 else 0, head hd),if r = 2 then 1 else 0)

def anchor (hd : 4 ≤ d) : Fin 3 ↪ Leg d where
  toFun := start hd
  inj' := by
    intro i j h
    simp only [start,Prod.mk.injEq] at h
    split_ifs at h <;> omega

theorem anchor_site (hd : 4 ≤ d) (move : Bool) (O X Y : A) (r : Fin 3) :
    whereAt move O X Y (owner move (anchor hd r)) = whereAt move O X Y r := by
  rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl|rfl|rfl <;> cases move <;> rfl

theorem ports (move : Bool) (O X Y : A) (i : Channel d) (s : Fin 2) :
    channelLeg move O X Y i s = whereAt move O X Y (channelLeg move 2 0 1 i s) := by
  rw [← channel_map (whereAt move O X Y) move 2 0 1 i s]
  cases move <;> rfl

variable [CommSemiring R] (P : PairProtocol R v) (hd : 4 ≤ d) (he : 2 ∣ d)

abbrev Label (d b k D : ℕ) := Option (Record (Key d b) (Fin 3) (Leg d) (Channel d) k d D)

def run (t : Label d b k D) : Patch k d D R :=
  optional (applyRecord (book P hd he)) t

theorem place (a : Input A X k d) (w : Row d → ℕ) (hw : ∀ i, w i < 2 ^ b)
    (move high : Bool) (O U V : A) (x : X → Bus (old w))
    (hr : ∀ i, ∃ t, ∀ y, a (whereAt move O U V (owner move i)) y t = List.ofFn (x y i)) :
    Piece (run (b := b) (D := D) P hd he) a (fun i ↦ whereAt move O U V (owner (d := d) move i))
      (channelLeg move O U V) (channelWidth he move high (length w 0) (length w 1) v)
      (fun y ↦ result P w high (x y)) :=
  Piece.panel (D := D) (book P hd he) (⟨w,hw⟩,move,high) a _
    (channelLeg move O U V) x (whereAt move O U V) (anchor hd)
    (anchor_site hd move O U V) (ports move O U V) hr

end PairDesk

end SuperlinearMcsp.LocalChart
