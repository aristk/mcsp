/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Dense

/-!
# One Shannon bound, including circuits without gates
-/

noncomputable section

namespace SuperlinearMcsp.Tables

open DenseMcsp Finset
open scoped Classical

/-- All input, gate and constant references fit into n bits. No lower
bound on the gate budget is needed. -/
theorem count_uniform (n s : ℕ) (h : n + s + 2 ≤ 2 ^ n) :
    (smallTables n s).card ≤ 2 ^ (s*n + 6*s + 2*n) := by
  apply (card_mcsp_le n s).trans
  calc
    _ ≤ ∑ _ ∈ range (s+1), 64^s * (2^n)^(s+1) := by
      refine sum_le_sum fun j hj ↦ (descCount_le j n).trans ?_
      have hs : j ≤ s := Nat.le_of_lt_succ (mem_range.mp hj)
      have hr : n+j+2 ≤ 2^n := by omega
      apply Nat.mul_le_mul
      · apply (Nat.mul_le_mul_right (16^j) (catalan_le_four_pow' j)).trans
        rw [← mul_pow]
        exact Nat.pow_le_pow_right (by decide : 0 < 64) hs
      · exact (Nat.pow_le_pow_left hr _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
    _ = (s+1)*(64^s * (2^n)^(s+1)) := by simp
    _ ≤ 2^n * (64^s * (2^n)^(s+1)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by
      rw [show (64:ℕ) = 2^6 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring

end SuperlinearMcsp.Tables
