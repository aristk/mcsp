/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.InitialBundles
import SuperlinearMcsp.LayerBudget

/-!
# Budgets at the later length

The same number of stages controls how many copies remain, the number
of layouts, and the total length of the final shared fields.
-/

noncomputable section

namespace SuperlinearMcsp.FinalLayer

open RegularNetwork hiding copies
open RegularNetwork.Family InitialBundles PreparedInput LaterScale Trigger
open scoped Classical

variable {H₀ H J₀ c v : ℕ}

theorem high_index (H₀ H : ℕ) :
    high H₀ H = copies H + FirstScale.consumed H₀ * stages H₀ H := Nat.add_comm _ _

theorem copies_pos (H : ℕ) : 0 < copies H := by unfold copies; omega

theorem scale_below (b : FirstScale.Fixed H₀) (H : ℕ) :
    2^stages H₀ H ≤ W H := by
  apply Nat.pow_le_pow_right (by decide)
  have := exponent b
  exact (Nat.div_le_div_left (by omega : 2 ≤ denominator H₀) (by decide : 0 < 2)).trans
    (Nat.le_succ _)

set_option exponentiation.threshold 65536 in
theorem final_bounds (b : FirstScale.Fixed H₀) (J₀ : ℕ) :
    ∃ N, ∀ H, N ≤ H →
      D H₀ ^ stages H₀ H ≤ U H ∧
      (D H₀ ^ 34)^stages H₀ H * (W H + J₀) ≤ U H * W H := by
  obtain ⟨N,hN⟩ := b.eventual 0 (J₀+1)
  obtain ⟨M,hM⟩ := ScaleTransfer.large_log N
  refine ⟨M,?_⟩
  intro H hh
  have hc := (hN H.log2 (hM H hh)).2.2
  rw [pow_zero,mul_one] at hc
  have hd := D_pos H₀
  have hw : 1 ≤ W H := Nat.two_pow_pos _
  let a := (D H₀^34)^stages H₀ H
  have ha : (J₀+1) * a ≤ U H := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.pow_le_pow_right hd (by decide : 34 ≤ 65536)) _)) ?_
    unfold D stages
    exact hc.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  constructor
  · have hs : D H₀ ≤ D H₀ ^ 34 := Nat.le_self_pow (by decide : 34 ≠ 0) _
    exact (Nat.pow_le_pow_left hs _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos J₀)).trans ha)
  · calc
      _ ≤ a * ((J₀+1)*W H) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [Nat.add_mul,one_mul,Nat.add_comm]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hw) _
      _ = (J₀+1)*a*W H := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ ha

end SuperlinearMcsp.FinalLayer
