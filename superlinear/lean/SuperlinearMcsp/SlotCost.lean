/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Slots
import Mathlib.Data.Fintype.Sum

/-!
# Power cost of both balancing graphs and both uniform graphs

The padding maximum does not change any fractional load. Every pair
examined by the maximum has exactly the same fractional demand. After
rounding it is the continuity of the maximum that bounds the overhead.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset PaddedRouting Price
open scoped Classical

variable {V E L R U : Type*} [Fintype V] [Fintype E] [Fintype L] [Fintype R]
  [Fintype U] [Nonempty V] {g h : Graph V E} {P : Routes g L} {Q : Routes h R}
  {w : V × V → ℝ} {u v : E → ℝ}

theorem fractional_cost (hw : ∀ i, 0 ≤ w i)
    (hp : Supplies P (rows w) (fun _ ↦ mean (rows w)) u)
    (hq : Supplies Q (cols w) (fun _ ↦ mean (cols w)) v) :
    PaddedRouting.cost beta (incidence U P Q) (amounts w P Q) =
      (volume beta u + volume beta v) +
      ((∑ _ : U, mean (rows w) ^ beta) + (∑ _ : U, mean (rows w) ^ beta)) := by
  simp only [PaddedRouting.cost, Fintype.sum_sum_type, width, load_left hw hp hq,
    load_right hw hp hq, load_first_leg hw hp hq, load_second_leg hw hp hq,
    ← means_equal, sup'_const, volume]

def rate (V : Type*) [Fintype V] (B : ℝ) := 2 ^ 94 * B * matrixRate V

theorem rate_pos {B : ℝ} (hB : 1 ≤ B) : 0 < rate V B := by
  have hb : 0 < B := by linarith
  unfold rate matrixRate
  positivity

theorem fractional_bound {B : ℝ} (hB : 1 ≤ B)
    (hu : (Fintype.card U : ℝ) ≤ 2 ^ 11 * B * Fintype.card V)
    (hw : ∀ i, 0 ≤ w i)
    (hp : Supplies P (rows w) (fun _ ↦ mean (rows w)) u)
    (hq : Supplies Q (cols w) (fun _ ↦ mean (cols w)) v)
    (hleft : volume beta u ≤ 2 ^ 92 * volume beta (rows w))
    (hright : volume beta v ≤ 2 ^ 92 * volume beta (cols w)) :
    PaddedRouting.cost beta (incidence U P Q) (amounts w P Q) ≤
      rate V B * volume beta w := by
  rw [fractional_cost hw hp hq, rate]
  have hb : 0 < B := by linarith
  have left := hleft.trans (mul_le_mul_of_nonneg_left (rows_bound hw) (by norm_num))
  have right := hright.trans (mul_le_mul_of_nonneg_left (cols_bound hw) (by norm_num))
  have mid := uniform_cost (by positivity) hu hw
  have hm : 0 ≤ matrixRate V * volume beta w := by
    refine mul_nonneg (by unfold matrixRate; positivity) ?_
    exact sum_nonneg fun i _ ↦ Real.rpow_nonneg (hw i) _
  linarith only [left, right, mid, hm, mul_le_mul_of_nonneg_right hB hm]

end SuperlinearMcsp.Flow
