/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ChannelWidths

/-!
# Widths of all new fields for the selected global placement
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Energy GlobalPrice GlobalDecompose
open scoped Classical

variable {M A : Type} {d : ℕ}

structure StepData (M A : Type) (d : ℕ) where
  mono : M → ℕ
  diag : Diagonal A d → ℕ
  left : PairKey A d → Fin (mStar d) → ℕ
  right : PairKey A d → Fin (mStar d) → ℕ
  high : PairKey A d → Bool
  v : ℕ

namespace StepData

variable (B : StepData M A d)

def raw (he : 2 ∣ d) (move : Bool) : M ⊕ Diagonal A d ⊕ PairFields A d → ℕ :=
  Sum.elim B.mono <| Sum.elim (fun z ↦ if move then 0 else B.diag z)
    (fun z ↦ channelWidth he move (B.high z.1)
      (widthSum (B.left z.1)) (widthSum (B.right z.1)) B.v z.2)

variable [Fintype M] [Fintype A]

def move : Bool := !chooseStay B.high d B.v B.mono B.diag B.left B.right

def width (he : 2 ∣ d) := B.raw he B.move

def cost := chosenActualTotal B.high d B.v B.mono B.diag B.left B.right

theorem stay_total (he : 2 ∣ d) :
    (∑ z, slotPower (B.raw he false z)) =
    stayActualTotal B.high d B.v B.mono B.diag B.left B.right := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  unfold stayActualTotal
  apply congrArg (monoCost B.mono + diagonalCost B.diag + ·)
  rw [Fintype.sum_prod_type]
  simp only [raw,Sum.elim_inr,stay_power,pairStayTotal]

theorem power_zero : slotPower 0 = 0 := by
  have hb : Price.beta ≠ 0 := by linarith [Price.parameters.1]
  rw [slotPower,Nat.cast_zero,Real.zero_rpow hb]

theorem move_total (he : 2 ∣ d) :
    (∑ z, slotPower (B.raw he true z)) = moveActualTotal B.high d B.v B.mono B.left B.right := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hz : (∑ z, slotPower (B.raw he true (.inr (.inl z)))) = 0 := by
    exact Finset.sum_eq_zero (fun _ _ ↦ power_zero)
  rw [hz,zero_add]
  unfold moveActualTotal
  apply congrArg (monoCost B.mono + ·)
  rw [Fintype.sum_prod_type]
  simp only [raw,Sum.elim_inr,move_power,pairMoveTotal]

theorem total (he : 2 ∣ d) : (∑ z, slotPower (B.width he z)) = B.cost := by
  unfold cost chosenActualTotal width move
  cases chooseStay B.high d B.v B.mono B.diag B.left B.right
  · exact B.move_total he
  · exact B.stay_total he

end StepData

end SuperlinearMcsp.RegularNetwork.Shape.Paint
