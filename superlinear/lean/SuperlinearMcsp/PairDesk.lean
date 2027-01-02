/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PanelRule
import SuperlinearMcsp.LocalPair

/-!
# The three roles of a wire pair use one table for both placements
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

namespace PairDesk

open Energy GlobalPrice RegularNetwork.Shape.Paint
variable {v : ℕ}

abbrev Row (d : ℕ) := Fin 2 × Fin (mStar d)
abbrev Leg (d : ℕ) := Row d × Fin 2
abbrev Sizes (d b : ℕ) := {w : Row d → ℕ // ∀ i, w i < 2 ^ b}
abbrev Key (d b : ℕ) := Sizes d b × Bool × Bool

def owner (move : Bool) (i : Leg d) : Fin 3 :=
  if i.2 = 0 then if i.1.1 = 0 then 0 else 1
  else if move then if i.1.1 = 0 then 1 else 0 else 2

def old (w : Row d → ℕ) (i : Leg d) : ℕ := w i.1

def side (w : Row d → ℕ) (s : Fin 2) (r : Fin (mStar d)) := w (s,r)

def length (w : Row d → ℕ) (s : Fin 2) := widthSum (side w s)

def word (w : Row d → ℕ) (s j : Fin 2) (x : Bus (old w)) : PairProtocol.Bits (length w s) :=
  flatten (side w s) (fun r ↦ x ((s,r),j))

theorem known (w : Row d → ℕ) (move : Bool) (s j : Fin 2) (b : Fin 3)
    (h : ∀ r, owner (d := d) move ((s,r),j) = b) :
    Known (atRole (owner move) (old w)) b (word w s j) := by
  intro x y he
  apply congrArg (flatten (side w s))
  exact funext fun r ↦ he ((s,r),j) (h r)

variable [CommSemiring R] (P : PairProtocol R v) (hd : 4 ≤ d) (he : 2 ∣ d)

def result (w : Row d → ℕ) (high : Bool) (x : Bus (old w)) :=
  (P (length w 0) (length w 1)).choose high
    (word w 0 0 x) (word w 1 0 x) (word w 0 1 x) (word w 1 1 x)

theorem identity (w : Row d → ℕ) (x : Bus (old w)) :
    (∑ high, result P w high x) = ∏ i : Row d, LocalProduct.check R (x (i,0)) (x (i,1)) := by
  rw [Fintype.sum_bool,result,result,(P _ _).choose_spec.1,Fintype.prod_prod_type,
    Fin.prod_univ_two]
  refine Eq.trans ?_ (congrArg₂ (· * ·)
    (check_flat (R := R) (side w 0) (fun r ↦ x ((0,r),0)) (fun r ↦ x ((0,r),1)))
    (check_flat (R := R) (side w 1) (fun r ↦ x ((1,r),0)) (fun r ↦ x ((1,r),1)))).symm
  change _ = LocalProduct.check R (word w 0 0 x) (word w 0 1 x) *
    LocalProduct.check R (word w 1 0 x) (word w 1 1 x)
  by_cases h : word w 0 0 x = word w 0 1 x <;>
    by_cases h' : word w 1 0 x = word w 1 1 x <;> simp [LocalProduct.check,h,h']

include hd in
theorem contract (w : Row d → ℕ) (move high : Bool) :
    Routes (atRole (owner move) (old w)) (channelLeg move 2 0 1)
      (channelWidth he move high (length w 0) (length w 1) v) (result P w high) := by
  cases move
  · exact stayContract hd he ((P _ _).choose_spec.2.1 high)
      (known w false 0 0 0 (fun _ ↦ rfl)) (known w false 1 0 1 (fun _ ↦ rfl))
      (known w false 0 1 2 (fun _ ↦ rfl)) (known w false 1 1 2 (fun _ ↦ rfl))
  · exact moveContract hd he ((P _ _).choose_spec.2.2 high) 2
      (known w true 0 0 0 (fun _ ↦ rfl)) (known w true 1 0 1 (fun _ ↦ rfl))
      (known w true 0 1 1 (fun _ ↦ rfl)) (known w true 1 1 0 (fun _ ↦ rfl))

def book (i : Key d b) : Panel (Fin 3) (Leg d) (Channel d) R :=
  Panel.make (contract P hd he i.1.val i.2.1 i.2.2)

end PairDesk

end SuperlinearMcsp.LocalChart
