/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ChannelWidths
import SuperlinearMcsp.WireEquality

/-!
# Grouping independent fields into transmissions

Each variable-length family has as many bit positions as its total
width. One fixed numbering works at both ends. The three stay
transmissions use three disjoint subfamilies.
-/

noncomputable section

namespace SuperlinearMcsp.LocalProduct

open PairProtocol GlobalPrice SlotPrice Energy
open RegularNetwork.Shape.Paint
open scoped Classical

variable {V X Y I R : Type} {H : View V X} {v : V} {n d : ℕ}

def toWord [Fintype I] (w : I → ℕ) {n : ℕ} (h : ∑ i, w i = n) : Bus w ≃ Bits n :=
  let e : (Σ i, Fin (w i)) ≃ Fin n := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sigma,Fintype.card_fin,h])
  { toFun := fun x j ↦ x (e.symm j).1 (e.symm j).2
    invFun := fun y i k ↦ y (e ⟨i,k⟩)
    left_inv := by
      intro x
      funext i k
      exact congrArg (fun z : Σ i, Fin (w i) ↦ x z.1 z.2) (e.symm_apply_apply ⟨i,k⟩)
    right_inv := by intro y; funext j; simp }

def flatten [Fintype I] (w : I → ℕ) : Bus w ≃ Bits (widthSum w) := toWord w rfl

theorem check_flat [CommSemiring R] [Fintype I] (w : I → ℕ) (x y : Bus w) :
    (∏ i, check R (x i) (y i)) = check R (flatten w x) (flatten w y) := by
  rw [check_prod]
  by_cases he : x = y
  · subst y; simp [check]
  · simp [check,he,(flatten w).injective.ne he]

abbrev XWords (d : ℕ) (high : Bool) (a b v : ℕ) :=
  Bus (balancedWidth (toX high a b v) (longSlots d))
abbrev YWords (d : ℕ) (high : Bool) (a b v : ℕ) :=
  Bus (balancedWidth (toY high a b v) (longSlots d))
abbrev XYWords (d : ℕ) (high : Bool) (a b v : ℕ) :=
  Bus (balancedWidth (direct high a b v) (sideSlots d))

def firstWord (hd : 4 ≤ d) (high : Bool) (a b v : ℕ) :
    XWords d high a b v ≃ Bits (toX high a b v) :=
  toWord _ (balancedWidth_sum _ _ (long_pos hd))

def secondWord (hd : 4 ≤ d) (high : Bool) (a b v : ℕ) :
    YWords d high a b v ≃ Bits (toY high a b v) :=
  toWord _ (balancedWidth_sum _ _ (long_pos hd))

def thirdWord (hd : 4 ≤ d) (high : Bool) (a b v : ℕ) :
    XYWords d high a b v ≃ Bits (direct high a b v) :=
  toWord _ (balancedWidth_sum _ _ (side_pos hd))

def stayWords (hd : 4 ≤ d) (he : 2 ∣ d) (high : Bool) (a b v : ℕ) :
    Bus (channelWidth he false high a b v) ≃
      Bits (toX high a b v) × Bits (toY high a b v) × Bits (direct high a b v) :=
  let f := balancedWidth (toX high a b v) (longSlots d)
  let g := balancedWidth (toY high a b v) (longSlots d)
  let h := balancedWidth (direct high a b v) (sideSlots d)
  (splitSum f (Sum.elim g h)).trans (Equiv.prodCongr (firstWord hd high a b v) <|
    (splitSum g h).trans (Equiv.prodCongr (secondWord hd high a b v) (thirdWord hd high a b v)))

def moveWord (hd : 4 ≤ d) (he : 2 ∣ d) (high : Bool) (a b v : ℕ) :
    Bus (channelWidth he true high a b v) ≃ Bits (across high a b v) :=
  toWord _ <| (Equiv.sum_comp (moveIndex he) (balancedWidth (across high a b v) _)).trans <|
    balancedWidth_sum _ _ (by unfold mStar; positivity)

end SuperlinearMcsp.LocalProduct
