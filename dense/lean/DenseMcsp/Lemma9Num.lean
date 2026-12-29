/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option linter.unusedSectionVars false

/-!
# Numerics for Lemma 9 (failure probability)

Parameters `μ = 13u + 14 + s`, `a₀ = 2^s`, `s ≥ u + 26`.
-/

namespace DenseMcsp

theorem exp_neg_nat_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2 : ℝ) ^ k := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h3 : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    have : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      rw [← Real.exp_natCast_mul, mul_one]
    rw [this]
    exact pow_le_pow_left₀ (by norm_num) h2 k
  rw [Real.exp_neg, one_div, inv_pow]
  exact inv_anti₀ (by positivity) h3

theorem half_pow_mono {x y : ℕ} (h : x ≤ y) : (1 / 2 : ℝ) ^ y ≤ (1 / 2 : ℝ) ^ x :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem eps_bound (u s T : ℕ) (hu : 1 ≤ u) (hs : u + 26 ≤ s) (hT : T ≤ 2 ^ (4 * u + 4)) :
    (T : ℝ) * ((2 : ℝ) ^ (3 * u + 10) * Real.exp (-((2 * 2 ^ s : ℕ) : ℝ)) +
        (2 : ℝ) ^ (3 * u + 10) * (1 / 2 : ℝ) ^ (2 ^ (6 * u + s))) +
      (2 : ℝ) ^ (2 ^ (11 * u + 15 + s)) * Real.exp (-((8 * 2 ^ (11 * u + 14 + s) : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) ^ (2 ^ s) := by
  set a : ℕ := 2 ^ s with ha
  set h : ℝ := (1 / 2 : ℝ) ^ a with hh
  have hpos : 0 < h := by positivity
  have h2a : (1 / 2 : ℝ) ^ (2 * a) = h ^ 2 := by rw [hh, ← pow_mul, mul_comm]
  -- the three pieces
  have e1 : Real.exp (-((2 * 2 ^ s : ℕ) : ℝ)) ≤ h ^ 2 := by
    rw [← h2a]; exact exp_neg_nat_le _
  have e2 : (1 / 2 : ℝ) ^ (2 ^ (6 * u + s)) ≤ h ^ 2 := by
    rw [← h2a]
    refine half_pow_mono ?_
    have h6 : 2 ≤ 2 ^ (6 * u) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (6 * u) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp : 2 ^ (6 * u + s) = 2 ^ (6 * u) * a := by rw [pow_add]
    rw [hp]
    exact Nat.mul_le_mul_right a h6
  have e3 : (2 : ℝ) ^ (2 ^ (11 * u + 15 + s)) * Real.exp (-((8 * 2 ^ (11 * u + 14 + s) : ℕ) : ℝ)) ≤ h ^ 2 := by
    have hk : 8 * 2 ^ (11 * u + 14 + s) = 4 * 2 ^ (11 * u + 15 + s) := by
      rw [show 11 * u + 15 + s = (11 * u + 14 + s) + 1 by ring, pow_succ]; ring
    rw [hk]
    refine le_trans (mul_le_mul_of_nonneg_left (exp_neg_nat_le _) (by positivity)) ?_
    set κ' := 2 ^ (11 * u + 15 + s) with hκ
    have : (2 : ℝ) ^ κ' * (1 / 2 : ℝ) ^ (4 * κ') = (1 / 2 : ℝ) ^ (3 * κ') := by
      have : (1 / 2 : ℝ) ^ (4 * κ') = (1 / 2 : ℝ) ^ (3 * κ') * (1 / 2 : ℝ) ^ κ' := by
        rw [← pow_add]; congr 1; ring
      rw [this, mul_comm ((1 / 2 : ℝ) ^ (3 * κ')), ← mul_assoc, ← mul_pow]; norm_num
    rw [this, ← h2a]
    refine half_pow_mono ?_
    have : 2 ^ s ≤ 2 ^ (11 * u + 15 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hTB : (T : ℝ) * (2 : ℝ) ^ (3 * u + 10) ≤ 2 ^ (7 * u + 14) := by
    have : (T : ℝ) ≤ 2 ^ (4 * u + 4) := by exact_mod_cast hT
    calc (T : ℝ) * 2 ^ (3 * u + 10) ≤ 2 ^ (4 * u + 4) * 2 ^ (3 * u + 10) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 ^ (7 * u + 14) := by rw [← pow_add]; congr 1; ring
  have hsum : (T : ℝ) * ((2 : ℝ) ^ (3 * u + 10) * Real.exp (-((2 * 2 ^ s : ℕ) : ℝ)) +
        (2 : ℝ) ^ (3 * u + 10) * (1 / 2 : ℝ) ^ (2 ^ (6 * u + s))) ≤ 2 ^ (7 * u + 15) * h ^ 2 := by
    calc _ = ((T : ℝ) * 2 ^ (3 * u + 10)) * (Real.exp (-((2 * 2 ^ s : ℕ) : ℝ)) +
          (1 / 2 : ℝ) ^ (2 ^ (6 * u + s))) := by ring
      _ ≤ 2 ^ (7 * u + 14) * (h ^ 2 + h ^ 2) :=
          mul_le_mul hTB (add_le_add e1 e2) (by positivity) (by positivity)
      _ = 2 ^ (7 * u + 15) * h ^ 2 := by rw [pow_succ 2 (7 * u + 14)]; ring
  have hbig : (2 : ℝ) ^ (7 * u + 16) * h ≤ 1 := by
    have hle : 7 * u + 16 ≤ a := by
      have h1 : u + 1 ≤ 2 ^ u := Nat.lt_two_pow_self
      have h2 : 2 ^ (u + 26) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
      have h3 : 2 ^ (u + 26) = 2 ^ 26 * 2 ^ u := by rw [pow_add]; ring
      have : (2 : ℕ) ^ 26 = 67108864 := by norm_num
      rw [ha]; nlinarith
    have : (2 : ℝ) ^ (7 * u + 16) ≤ 2 ^ a := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
    calc (2 : ℝ) ^ (7 * u + 16) * h ≤ 2 ^ a * h := mul_le_mul_of_nonneg_right this hpos.le
      _ = 1 := by rw [hh, ← mul_pow]; norm_num
  calc _ ≤ 2 ^ (7 * u + 15) * h ^ 2 + h ^ 2 := add_le_add hsum e3
    _ ≤ 2 ^ (7 * u + 16) * h ^ 2 := by
        have : (1 : ℝ) ≤ 2 ^ (7 * u + 15) := one_le_pow₀ (by norm_num)
        rw [pow_succ 2 (7 * u + 15)]; nlinarith [sq_nonneg h]
    _ ≤ h := by nlinarith [mul_nonneg hpos.le hpos.le]

end DenseMcsp
