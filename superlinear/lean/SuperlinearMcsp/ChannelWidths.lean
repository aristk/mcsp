/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.CrossFrame
import SuperlinearMcsp.PairProtocol

/-!
# Exact widths of the channels in each placement

The exit to each neighbor and the direct connection between neighbors
have separate fixed slot sets at stay. All three sets are reused for
one common transmission at move.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Energy GlobalPrice SlotPrice
open scoped Classical

variable {d : ℕ}

export PairProtocol (toX toY direct across)

def stayWidth (high : Bool) (a b v : ℕ) : Channel d → ℕ :=
  Sum.elim (balancedWidth (toX high a b v) _) <|
    Sum.elim (balancedWidth (toY high a b v) _) (balancedWidth (direct high a b v) _)

def channelWidth (he : 2 ∣ d) (move high : Bool) (a b v : ℕ) (c : Channel d) : ℕ :=
  if move then balancedWidth (across high a b v) (2 * mStar d) (moveIndex he c)
  else stayWidth high a b v c

theorem stay_power (he : 2 ∣ d) (high : Bool) (a b v : ℕ) :
    (∑ c, slotPower (channelWidth he false high a b v c)) = pairStay high d a b v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  cases high <;> rfl

theorem move_power (he : 2 ∣ d) (high : Bool) (a b v : ℕ) :
    (∑ c, slotPower (channelWidth he true high a b v c)) = pairMove high d a b v := by
  have hc := Equiv.sum_comp (moveIndex he)
    (fun j ↦ slotPower (balancedWidth (across high a b v) (2*mStar d) j))
  refine hc.trans ?_
  cases high <;> rfl

theorem long_pos (hd : 4 ≤ d) : 0 < longSlots d := by
  have hs : 4 ≤ mStar d := by unfold mStar; nlinarith
  unfold longSlots
  omega

theorem side_pos (hd : 4 ≤ d) : 0 < sideSlots d := by
  have hs : 4 ≤ mStar d := by unfold mStar; nlinarith
  unfold sideSlots
  omega

theorem stay_sum (hd : 4 ≤ d) (high : Bool) (a b v : ℕ) :
    (∑ c : Channel d, stayWidth high a b v c) =
    toX high a b v + toY high a b v + direct high a b v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← Nat.add_assoc]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (balancedWidth_sum _ _ (long_pos hd))
    (balancedWidth_sum _ _ (long_pos hd))) (balancedWidth_sum _ _ (side_pos hd))

theorem channel_sum (hd : 4 ≤ d) (he : 2 ∣ d) (move high : Bool) (a b v : ℕ)
    (hv : 24 ≤ v) :
    (∑ c, channelWidth he move high a b v c) =
    if move = high then a+b else a+b - min a b / v := by
  have hs := Nat.div_mul_le_self (min a b) v
  have hl := Nat.mul_le_mul_right (min a b / v) hv
  have ht : 24*(min a b/v) ≤ min a b := by rw [Nat.mul_comm] at hs; omega
  cases move
  · change (∑ c : Channel d, stayWidth high a b v c) = _
    rw [stay_sum hd]
    cases high <;> simp [toX,toY,direct]
    omega
  · have hm : 0 < 2 * mStar d := by unfold mStar; positivity
    have hu := Equiv.sum_comp (moveIndex he) (balancedWidth (across high a b v) (2*mStar d))
    refine hu.trans ((balancedWidth_sum _ _ hm).trans ?_)
    cases high <;> rfl

theorem channel_bound (hd : 4 ≤ d) (he : 2 ∣ d) (move high : Bool) (a b v : ℕ)
    (hv : 24 ≤ v) (c : Channel d) :
    channelWidth he move high a b v c ≤ a+b := by
  refine (Finset.single_le_sum (f := channelWidth he move high a b v)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)).trans ?_
  rw [channel_sum hd he move high a b v hv]
  split
  · exact le_rfl
  · exact Nat.sub_le _ _

end SuperlinearMcsp.RegularNetwork.Shape.Paint
