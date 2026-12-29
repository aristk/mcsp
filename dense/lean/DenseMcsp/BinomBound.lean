/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# `C(n, j) ≤ (e n / j)^j`
-/

namespace DenseMcsp

theorem choose_le_exp_pow (n j : ℕ) (hj : 1 ≤ j) :
    (n.choose j : ℝ) ≤ (Real.exp 1 * n / j) ^ j := by
  have h1 := Nat.choose_le_pow_div (α := ℝ) j n
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h2 := Real.pow_div_factorial_le_exp (x := (j : ℝ)) (by positivity) j
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h3 : (1 : ℝ) / j.factorial ≤ Real.exp j / (j : ℝ) ^ j := by
    rw [div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2
    nlinarith
  calc (n.choose j : ℝ) ≤ (n : ℝ) ^ j / j.factorial := h1
    _ = (n : ℝ) ^ j * (1 / j.factorial) := by ring
    _ ≤ (n : ℝ) ^ j * (Real.exp j / (j : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Real.exp 1 * n / j) ^ j := by
        rw [div_pow, mul_pow, ← Real.exp_natCast_mul]
        simp only [mul_one]
        field_simp

theorem exp_one_pow_five_le : Real.exp 1 ^ 5 ≤ 149 := by
  have h := Real.exp_one_lt_d9
  have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 1 ≤ 2.72 := by linarith
  calc Real.exp 1 ^ 5 ≤ (2.72 : ℝ) ^ 5 := pow_le_pow_left₀ h0 h2 5
    _ ≤ 149 := by norm_num

/-- The term of the union bound for the sparse map: `C(2h, j) C(h, 4j) (4j/h)^{8j} ≤ 16^{-j}`
for `1 ≤ j` and `128 j ≤ h`. -/
theorem sparse_term (h j : ℕ) (hj : 1 ≤ j) (hjh : 128 * j ≤ h) :
    ((2 * h).choose j : ℝ) * (h.choose (4 * j) : ℝ) * (4 * j / (h : ℝ)) ^ (8 * j) ≤
      (1 / 16 : ℝ) ^ j := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hh0 : (0 : ℝ) < h := by
    have : 0 < h := by omega
    exact_mod_cast this
  have h1 := choose_le_exp_pow (2 * h) j hj
  have h2 := choose_le_exp_pow h (4 * j) (by omega)
  have hrj : (j : ℝ) / h ≤ 1 / 128 := by
    rw [div_le_div_iff₀ hh0 (by norm_num)]
    have : (128 * j : ℝ) ≤ h := by exact_mod_cast hjh
    linarith
  have hkey : (Real.exp 1 * ((2 * h : ℕ) : ℝ) / j) * (Real.exp 1 * h / ((4 * j : ℕ) : ℝ)) ^ 4 *
      (4 * j / (h : ℝ)) ^ 8 = 512 * Real.exp 1 ^ 5 * ((j : ℝ) / h) ^ 3 := by
    push_cast
    field_simp
    ring
  have hbase : 512 * Real.exp 1 ^ 5 * ((j : ℝ) / h) ^ 3 ≤ 1 / 16 := by
    have h0 : (0 : ℝ) ≤ (j : ℝ) / h := by positivity
    have hc : ((j : ℝ) / h) ^ 3 ≤ (1 / 128) ^ 3 := pow_le_pow_left₀ h0 hrj 3
    have he := exp_one_pow_five_le
    have he0 : (0 : ℝ) ≤ Real.exp 1 ^ 5 := by positivity
    calc 512 * Real.exp 1 ^ 5 * ((j : ℝ) / h) ^ 3 ≤ 512 * 149 * (1 / 128) ^ 3 := by
          apply mul_le_mul (by nlinarith) hc (by positivity) (by positivity)
      _ ≤ 1 / 16 := by norm_num
  have hpow : ((2 * h).choose j : ℝ) * (h.choose (4 * j) : ℝ) * (4 * j / (h : ℝ)) ^ (8 * j) ≤
      (Real.exp 1 * ((2 * h : ℕ) : ℝ) / j) ^ j * (Real.exp 1 * h / ((4 * j : ℕ) : ℝ)) ^ (4 * j) *
        (4 * j / (h : ℝ)) ^ (8 * j) := by
    apply mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) le_rfl (by positivity)
      (by positivity)
  calc _ ≤ _ := hpow
    _ = ((Real.exp 1 * ((2 * h : ℕ) : ℝ) / j) * (Real.exp 1 * h / ((4 * j : ℕ) : ℝ)) ^ 4 *
        (4 * j / (h : ℝ)) ^ 8) ^ j := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ (1 / 16 : ℝ) ^ j := by
        rw [hkey]
        exact pow_le_pow_left₀ (by positivity) hbase j

end DenseMcsp
