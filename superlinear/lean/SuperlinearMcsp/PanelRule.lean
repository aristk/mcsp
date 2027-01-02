/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PieceFinish

/-!
# A single table of local equations shared by all occurrences of a protocol
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

def atRole (owner : J → B) (w : J → ℕ) : View B (Bus w) :=
  fun b x y ↦ ∀ i, owner i = b → x i = y i

structure Panel (B J I R : Type) [Fintype B] [Fintype I] [DecidableEq I] [CommSemiring R] where
  old : J → ℕ
  new : I → ℕ
  owner : J → B
  leg : I → Fin 2 → B
  value : Bus old → R
  rule : B → Bus old × Bus new → R
  localRule : ∀ b x y, together (atRole owner old) (visible leg new) b x y → rule b x = rule b y
  total : ∀ x, (∑ y, ∏ b, rule b (x,y)) = value x

variable [Fintype B] [Fintype I] [DecidableEq I] [CommSemiring R]

def Panel.make {owner : J → B} {w : J → ℕ} {site : I → Fin 2 → B} {u : I → ℕ}
    {f : Bus w → R} (h : Routes (atRole owner w) site u f) : Panel B J I R where
  old := w
  new := u
  owner := owner
  leg := site
  value := f
  rule := h.choose_spec.1.choose
  localRule := h.choose_spec.1.choose_spec.1
  total := fun x ↦ by
    simp only [h.choose_spec.1.choose_spec.2]
    exact h.choose_spec.2 x

def readField {Y : Type} (src : Y → Bits) (key : Option Y) (w : ℕ) : PairProtocol.Bits w :=
  fun i ↦ ((key.map src).getD [])[i.val]?.getD false

theorem readField_eq {Y : Type} {src : Y → Bits} {j : Y} {z : PairProtocol.Bits n}
    (h : src j = List.ofFn z) : readField src (some j) n = z := by
  funext i
  simp [readField,h,i.isLt]

abbrev Record (K B J I : Type) (k d D : ℕ) :=
  K × B × (J → Option (Slot k d)) × (I → Option (Fin D))

def applyRecord (book : K → Panel B J I R) (t : Record K B J I k d D) : Patch k d D R :=
  fun x y ↦ (book t.1).rule t.2.1
    ((fun i ↦ readField x (t.2.2.1 i) ((book t.1).old i)),
      fun i ↦ readField y (t.2.2.2 i) ((book t.1).new i))

def optional (r : L → Patch k d D R) : Option L → Patch k d D R
  | none => fun _ _ ↦ 1
  | some t => r t

end SuperlinearMcsp.LocalChart
