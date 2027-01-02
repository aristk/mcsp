/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GroupRounds
import SuperlinearMcsp.StepLabel
import SuperlinearMcsp.LoopRules
import SuperlinearMcsp.PatchRecords

/-!
# The additive cost of grouping instructions is linear in the width of an index
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d D k m v b s l a T : ℕ}

open Trigger

private def Scales (f : ℕ → ℕ) := ∀ b, f b ≤ f 1 * (b + 1)

private theorem constant (c : ℕ) : Scales (fun _ ↦ c) :=
  fun _ ↦ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem address : Scales (fun b ↦ b) :=
  fun b ↦ by simp

private theorem plus {f g : ℕ → ℕ} (h : Scales f) (j : Scales g) :
    Scales (fun b ↦ f b + g b) :=
  fun b ↦ (Nat.add_le_add (h b) (j b)).trans_eq (Nat.add_mul _ _ _).symm

private theorem times (c : ℕ) {f : ℕ → ℕ} (h : Scales f) :
    Scales (fun b ↦ c * f b) :=
  fun b ↦ (Nat.mul_le_mul_left c (h b)).trans_eq (Nat.mul_assoc _ _ _).symm

theorem loop_charge (d b : ℕ) :
    LoopRules.length d b ≤ LoopRules.length d 1 * (b+1) := by
  unfold LoopRules.length
  rw [Nat.mul_comm b d,Nat.mul_comm 1 d]
  exact plus (constant d) (plus (times d address) (constant (d*d))) b

theorem program_charge (d b : ℕ) : programBits d b ≤ programBits d 1 * (b+1) := by
  suffices h : Scales (programBits d) from h b
  unfold programBits opBits pairBits
  repeat' first | apply constant | exact address | apply plus | apply times

def expense (d b : ℕ) := LocalChart.bits (groupFactor d) d b
  (LoopRules.length d b) (programBits d b) + LoopRules.length (nextDegree d) b

theorem step_charge (d b s : ℕ) :
    LocalChart.bits (groupFactor d) d b (s + LoopRules.length d b) (programBits d b) +
      LoopRules.length (nextDegree d) b ≤ groupFactor d * s + expense d 1 * (b+1) := by
  have hh : Scales (expense d) := by
    unfold expense LocalChart.bits
    apply plus _ (loop_charge _)
    apply plus
    · exact times _ (plus (loop_charge _) address)
    · exact plus (times _ address) (program_charge _)
  refine le_trans (b := groupFactor d*s + expense d b) ?_ (Nat.add_le_add_left (hh b) _)
  unfold expense LocalChart.bits
  exact le_of_eq (by ring)

def extra (t : ℕ) : ℕ → ℕ
  | 0 => LoopRules.length (2^t) 1
  | r+1 => 2^groupBits (degreeBits t r) * extra t r + expense (2^degreeBits t r) 1

end SuperlinearMcsp.RegularNetwork.Family
