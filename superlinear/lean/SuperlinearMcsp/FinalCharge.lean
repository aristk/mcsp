/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.FirstLabels
import SuperlinearMcsp.LabelIteration

/-!
# A single U-bounded short field for labels at all surviving positions
-/

noncomputable section

namespace SuperlinearMcsp.FinalLayer

open RegularNetwork hiding copies
open RegularNetwork.Family InitialBundles PreparedInput LaterScale Trigger
open GraphPackets
open scoped Classical

variable {H₀ H J₀ c v K : ℕ}

def ruleCost (H₀ K : ℕ) :=
  11 + LoopRules.length (baseDegree H₀) 1 + LoopRules.length (baseDegree H₀) 1 + fixedCharge H₀ K

theorem before_power (H₀ K H : ℕ) :
    initialSize H₀ H + LoopRules.length (baseDegree H₀) (field H) +
      stages H₀ H * (fixedCharge H₀ K * (field H + 1)) ≤
      4 * ruleCost H₀ K * (H.log2 + 1)^2 := by
  let c := LoopRules.length (baseDegree H₀) 1
  let d := fixedCharge H₀ K
  let n := H.log2
  have hs : stages H₀ H ≤ n := Nat.div_le_self _ _
  have hx : 11+c+c+stages H₀ H*d ≤ (11+c+c+d) * (n+1) := by
    refine (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _).trans ?_
    have : 0 ≤ n * (11+c+c) := Nat.zero_le _
    nlinarith only [this,Nat.zero_le d]
  calc
    _ ≤ (11+c+c+stages H₀ H*d) * (field H + 1) := by
      rw [Nat.add_mul,Nat.add_mul (11+c),Nat.mul_assoc (stages H₀ H)]
      exact Nat.add_le_add (Nat.add_le_add (initial_size _ _) (loop_charge _ _)) le_rfl
    _ ≤ ((11+c+c+d) * (n+1)) * (4*(n+1)) :=
      Nat.mul_le_mul hx (by unfold field; change n+3+1 ≤ _; omega)
    _ = _ := by change _ = 4 * (11+c+c+d) * (n+1)^2; ring

set_option exponentiation.threshold 65536 in
theorem label_limits (f : FirstScale.Fixed H₀) (K : ℕ) :
    ∃ N, ∀ H, N ≤ H →
      labelBudget H₀ K (field H) (initialSize H₀ H) (stages H₀ H) ≤ U H ∧
      D H₀ ^ stages H₀ H * (3 * W H) ≤ U H * W H := by
  obtain ⟨N,hN⟩ := f.eventual 2 (4 * ruleCost H₀ K)
  obtain ⟨M,hM⟩ := ScaleTransfer.large_log N
  refine ⟨M,?_⟩
  intro H hh
  have hc := (hN H.log2 (hM H hh)).2.2
  let n := H.log2
  let y := D H₀ ^ stages H₀ H
  have hy : y ≤ (D H₀ ^ 65536) ^ stages H₀ H :=
    Nat.pow_le_pow_left (Nat.le_self_pow (by decide : 65536 ≠ 0) _) _
  have hu : y * (4 * ruleCost H₀ K * (n + 1)^2) ≤ U H := by
    rw [← Nat.mul_assoc,Nat.mul_comm y]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy)) ?_
    exact hc.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  constructor
  · exact (Nat.mul_le_mul_left y (before_power H₀ K H)).trans hu
  · have h3 : 3 ≤ 4 * ruleCost H₀ K * (n + 1)^2 :=
      le_trans (b := 4 * ruleCost H₀ K) (by unfold ruleCost; omega)
        (Nat.le_mul_of_pos_right _ (by positivity))
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left y h3).trans hu)

end SuperlinearMcsp.FinalLayer
