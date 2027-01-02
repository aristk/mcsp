/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnChoice
import SuperlinearMcsp.ColumnPorts
import SuperlinearMcsp.ColumnRestore
import SuperlinearMcsp.LabelGroupScale

/-!
# Bounding the number of sources needed by the table for each grouping step
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open Family WordRead GraphPackets
open scoped Classical

variable {p q t n d m s v b k H : ℕ}

def simpleCost (p q n d : ℕ) :=
  line p q n d (oldCost p q n d) + 2 * nextDegree d + 2

def panelCost (p q n d m : ℕ) :=
  pairDataCost p q n d m + 1 + 2*mStar d*(2*nextDegree d) + 2*mStar d*2

def anchorCost (p q n d m : ℕ) :=
  simpleCost p q n d+1 + (simpleCost p q n d+1 + (panelCost p q n d m+1) + 1)

def fromTagsCost (p q n d m : ℕ) :=
  fromEndsCost q n d (fromKindCost p q n d (anchorCost p q n d m))

def groupCost (p q n d m : ℕ) :=
  patchCost (groupFactor d) d (Fintype.card (Omega n)) m (parentCost q n d)
    (selectCost p q n d m + fromTagsCost p q n d m)

def stepCost (p q n d m : ℕ) :=
  loopCost (nextDegree d) (groupCost p q n d (loopCost d m))

namespace Cost

def Fits (k m e a : ℕ) := a ≤ k^e*m

variable {a b e l : ℕ}

theorem first (h : a ≤ m) : Fits k m 0 a := by simpa [Fits] using h

theorem small (hm : 1 ≤ m) (h : a ≤ k) : Fits k m 1 a := by
  simp only [Fits,pow_one]
  exact h.trans (Nat.le_mul_of_pos_right _ hm)

theorem plus (hk : 2 ≤ k) (ha : Fits k m e a) (hb : Fits k m l b) :
    Fits k m (max e l + 1) (a+b) := by
  have ha' := Nat.pow_le_pow_right (n := k) (by omega) (le_max_left e l)
  have hb' := Nat.pow_le_pow_right (n := k) (by omega) (le_max_right e l)
  unfold Fits at *
  rw [pow_succ',mul_assoc]
  refine (Nat.add_le_add (ha.trans (Nat.mul_le_mul_right m ha'))
    (hb.trans (Nat.mul_le_mul_right m hb'))).trans ?_
  rw [← two_mul]
  exact Nat.mul_le_mul_right _ hk

theorem times (ha : a ≤ k) (hb : Fits k m e b) : Fits k m (e+1) (a*b) := by
  unfold Fits at *
  rw [pow_succ',mul_assoc]
  exact Nat.mul_le_mul ha hb

theorem times' (hb : b ≤ k) (ha : Fits k m e a) : Fits k m (e+1) (a*b) := by
  rw [mul_comm];exact times hb ha

theorem atMost (hk : 2 ≤ k) (ha : Fits k m e a) (he : e ≤ l) : a ≤ k^l*m :=
  le_trans ha (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) he))

end Cost

def stepFactor (t : ℕ) := (2^groupBits t)^64

set_option maxHeartbeats 1500000 in
theorem stepCost_le {p q n d k m : ℕ} (hm : 1 ≤ m) (hp : p ≤ m) (hq : q ≤ m)
    (hk : groupFactor d = k) (hn : n ≤ k) (hs : samples n ≤ k)
    (ho : Fintype.card (Omega n) ≤ k) (h₀ : 4 ≤ d) :
    stepCost p q n d m ≤ k^64*m := by
  have hd : d ≤ k := by rw [← hk,groupFactor]; exact Nat.le_mul_of_pos_left _ (by unfold mStar; positivity)
  have hkk : k ≤ k := le_rfl
  have h₀' : 0 ≤ k := Nat.zero_le _
  have h₁ : 1 ≤ k := by omega
  have h₂ : 2 ≤ k := by omega
  have h₄ : 4 ≤ k := by omega
  have hm' : mStar d ≤ k := by
    rw [← hk,groupFactor]
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hkind : Fintype.card (Kind d) ≤ k := by
    simp only [Kind,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    rw [← hk,groupFactor]
    exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [stepCost,groupCost,loopCost,LoopRules.length,patchCost,selectCost,fromTagsCost,
    fromEndsCost,fromKindCost,anchorCost,simpleCost,panelCost,pairDataCost,oldCost,groupSlotCost,
    kindCost,shiftCost,widthCost,channel,paired,line,slotCost,parentCost,pairCost,paintCost,
    nextDegree,hk,Nat.zero_mul,Nat.zero_add,mul_assoc]
  apply Cost.atMost h₂
  · repeat' first
      | exact Cost.first hp
      | exact Cost.first hq
      | exact Cost.first (Nat.le_refl m)
      | apply Cost.small hm; assumption
      | apply Cost.plus h₂
      | apply Cost.times; assumption
      | apply Cost.times'; assumption
  · decide

end SuperlinearMcsp.Column
