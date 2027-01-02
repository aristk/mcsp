/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Balanced

/-!
# Power bounds for the row, column and uniform loads in Section 12.3
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Price Finset

variable {V : Type*} [Fintype V] [Nonempty V]

theorem matrix_power {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i) ^ beta ≤ (Fintype.card V : ℝ) ^ (beta - 1) * (∑ i, x i ^ beta) := by
  let D := (Fintype.card V : ℝ)
  have hd : 0 < D := by unfold D; exact_mod_cast Fintype.card_pos
  have he : ∑ i, x i = D * mean x := by
    unfold mean
    exact (mul_inv_cancel_left₀ hd.ne' _).symm
  have hh := mean_power hx powers.hb
  rw [he, Real.mul_rpow hd.le (mean_nonneg hx)]
  calc
    _ = D ^ (beta - 1) * (D * mean x ^ beta) := by
      rw [← mul_assoc, mul_comm (D ^ (beta - 1)) D, product_power hd.le powers.hb]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg hd.le _)

def matrixRate (V : Type*) [Fintype V] := (Fintype.card V : ℝ) ^ (beta - 1)

variable {w : V × V → ℝ}

theorem rows_bound (hw : ∀ i, 0 ≤ w i) :
    volume beta (rows w) ≤ matrixRate V * volume beta w := by
  unfold volume rows
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_le_sum (fun i _ ↦ matrix_power (x := fun j ↦ w (i, j)) (fun _ ↦ hw _))

theorem cols_bound (hw : ∀ i, 0 ≤ w i) :
    volume beta (cols w) ≤ matrixRate V * volume beta w := by
  unfold volume cols
  rw [Fintype.sum_prod_type, sum_comm (f := fun i j ↦ w (i, j) ^ beta), mul_sum]
  exact sum_le_sum (fun j _ ↦ matrix_power (x := fun i ↦ w (i, j)) (fun _ ↦ hw _))

omit [Nonempty V] in
theorem means_equal (w : V × V → ℝ) : mean (rows w) = mean (cols w) := by
  unfold mean rows cols
  rw [sum_comm]

/-- Number of edges per copy of the uniform leg, measured in multiples
of the number of vertices. -/
theorem uniform_cost {U : Type*} [Fintype U] {K : ℝ} (hk : 0 ≤ K)
    (hu : (Fintype.card U : ℝ) ≤ K * Fintype.card V)
    (hw : ∀ i, 0 ≤ w i) :
    (∑ _ : U, mean (rows w) ^ beta) ≤ K * (matrixRate V * volume beta w) := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  have h := (mean_power (rows_nn hw) powers.hb).trans (rows_bound hw)
  refine (mul_le_mul_of_nonneg_right hu (Real.rpow_nonneg (mean_nonneg (rows_nn hw)) _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h hk

end SuperlinearMcsp.Flow
