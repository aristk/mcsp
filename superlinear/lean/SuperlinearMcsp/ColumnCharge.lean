/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnGrowth
import SuperlinearMcsp.LabelIteration

/-!
# The local source budget telescopes with the consumed copy digits
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open Family WordRead GraphPackets DegreeCodedRestore Trigger
open scoped Classical

variable {p q t n d m s v b k H : ℕ}

theorem one_budget {g : ℕ} (h : p = g + groupBits t) (ht : 2 ≤ t)
    (hm : 1 ≤ m) (hp : p ≤ m) :
    stepCost p (g+t) (t+1) (2^t) m ≤ stepFactor t*m := by
  have hc : samples (t+1) ≤ groupBits t := by unfold samples groupBits;omega
  have hs : samples (t+1) ≤ 2^groupBits t := hc.trans (Nat.lt_two_pow_self.le)
  refine stepCost_le hm hp (by unfold groupBits at h;omega)
    (group_size t) (by unfold samples at hs;omega) hs ?_ ?_
  · rw [omega_card]
    exact Nat.pow_le_pow_right (by decide) (by unfold groupBits;omega)
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) ht

theorem degree_le (f : FirstScale.Fixed H) : baseDegree H ≤ D H := by
  have hs := split_bits f
  rw [← telescoping] at hs
  rw [power_D]
  exact Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans hs)

theorem loop_le (f : FirstScale.Fixed H) (hm : 1 ≤ m) :
    loopCost (baseDegree H) m ≤ D H^8 * m := by
  have hk := D_large f
  have hd := degree_le f
  have h₁ : 1 ≤ D H := by omega
  simp only [loopCost,LoopRules.length,zero_mul,zero_add]
  apply Cost.atMost hk
  · repeat' first
      | exact Cost.first (Nat.le_refl m)
      | apply Cost.small hm; assumption
      | apply Cost.plus hk
      | apply Cost.times; assumption
  · decide

def reserve (f : FirstScale.Fixed H) := 1 + span H + Fintype.card (BaseIntEdges f)

theorem reserve_pos (f : FirstScale.Fixed H) : 1 ≤ reserve f := by unfold reserve; omega

theorem end_le (f : FirstScale.Fixed H) (hm : reserve f ≤ m) :
    endCost f m ≤ D H^32 * m := by
  have hk := D_large f
  have hd := degree_le f
  have hm' := (reserve_pos f).trans hm
  have hx : span H ≤ m := by unfold reserve at hm;omega
  have hf : Fintype.card (BaseIntEdges f) ≤ m := by unfold reserve at hm;omega
  have h₁ : 1 ≤ D H := by omega
  have hkk : D H ≤ D H := le_rfl
  simp only [endCost,restoreCost,restoreWidthCost,restoreLabelCost,patchCost,loopCost,
    LoopRules.length,one_mul,zero_mul,zero_add,add_zero,mul_assoc]
  apply Cost.atMost hk
  · repeat' first
      | exact Cost.first (Nat.le_refl m)
      | exact Cost.first hx
      | exact Cost.first hf
      | apply Cost.small hm'; assumption
      | apply Cost.plus hk
      | apply Cost.times; assumption
  · decide

def inner (t r m : ℕ) := (2^groupedBits t r)^64 * loopCost (2^t) m

theorem inner_le (t r m : ℕ) : m ≤ inner t r m :=
  le_trans (show m ≤ loopCost (2^t) m by unfold loopCost;omega)
    (Nat.le_mul_of_pos_left _ (pow_pos (Nat.two_pow_pos _) _))

theorem inner_succ (t r m : ℕ) :
    stepFactor (degreeBits t r) * inner t r m = inner t (r+1) m := by
  unfold inner stepFactor
  rw [groupedBits,← mul_assoc,← mul_pow,mul_comm (2^groupBits (degreeBits t r)),
    ← pow_add]
  rfl

theorem round_budget (f : FirstScale.Fixed H) (hm : reserve f ≤ m)
    (hk : k ≤ D H) :
    endCost f (inner (FirstScale.initial H) (rounds H) m + k) ≤ D H^128 * m := by
  have hm' := (reserve_pos f).trans hm
  have hi := inner_le (FirstScale.initial H) (rounds H) m
  have hu : inner (FirstScale.initial H) (rounds H) m ≤ D H^72*m := by
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (bundle_le f) 64) (loop_le f hm')) ?_
    rw [← mul_assoc,← pow_add]
  have hD := D_large f
  have hk' : k ≤ D H^72*m := hk.trans
    ((Nat.le_self_pow (by decide : 72 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ hm'))
  refine le_trans (end_le f ((hm.trans hi).trans (Nat.le_add_right _ _))) ?_
  have hsum : inner (FirstScale.initial H) (rounds H) m + k ≤ D H ^ 73 * m := by
    refine le_trans (Nat.add_le_add hu hk') ?_
    rw [← two_mul,pow_succ' (D H) 72,mul_assoc (D H)]
    exact Nat.mul_le_mul_right _ hD
  refine le_trans (Nat.mul_le_mul_left _ hsum) ?_
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (D_pos H) (by decide))

end SuperlinearMcsp.Column
