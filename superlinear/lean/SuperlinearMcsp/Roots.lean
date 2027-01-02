/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Relating the dyadic scale to real powers

This file handles the positive constant in the sparse lower bound and the
eventual logarithmic margin for each fixed inner threshold.
-/

namespace SuperlinearMcsp.Roots

variable {n d : ℕ}

theorem dyadic (hn : 0 < n) (hd : 0 < d) :
    (↑(2 ^ (n.log2 / d) : ℕ) : ℝ) ≤ (n : ℝ) ^ (d : ℝ)⁻¹ ∧
    (n : ℝ) ^ (d : ℝ)⁻¹ ≤ 2 * ↑(2 ^ (n.log2 / d) : ℕ) := by
  have hlo : (2 ^ (n.log2 / d) : ℕ) ^ d ≤ n := by
    rw [← Nat.pow_mul]
    exact (Nat.le_log2 hn.ne').mp (Nat.div_mul_le_self _ _)
  have hhi : n ≤ (2 * 2 ^ (n.log2 / d) : ℕ) ^ d := by
    rw [Nat.mul_comm, ← Nat.pow_succ, ← Nat.pow_mul]
    exact ((Nat.log2_lt hn.ne').mp (by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ _ hd)).le
  have hl : (↑(2 ^ (n.log2 / d) : ℕ) : ℝ) ^ d ≤ n := by exact_mod_cast hlo
  have hu : (n : ℝ) ≤ (2 * ↑(2 ^ (n.log2 / d) : ℕ) : ℝ) ^ d := by exact_mod_cast hhi
  constructor
  · have h := Real.rpow_le_rpow (by positivity) hl (show 0 ≤ (d : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at h
  · have h := Real.rpow_le_rpow (by positivity) hu (show 0 ≤ (d : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hd.ne'] at h

theorem absorb {σ c : ℝ} (hs : 0 < σ) (hc : 0 < c) :
    ∃ d N : ℕ, 0 < d ∧ ∀ n : ℕ, N ≤ n →
      (↑(2 ^ (n.log2 / d) : ℕ) : ℝ) ≤ c * (n : ℝ) ^ σ := by
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / σ)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  have hp : (0 : ℝ) < d := lt_trans (by positivity) hd
  have hd' : 0 < d := by exact_mod_cast hp
  have hs' : (d : ℝ)⁻¹ * 2 ≤ σ := by
    have := (div_lt_iff₀ hs).mp hd
    rw [inv_mul_le_iff₀ hp]
    exact this.le
  refine ⟨d, 2 ^ (k * d), hd', ?_⟩
  intro n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hkn := (Nat.le_div_iff_mul_le hd').mpr ((Nat.le_log2 hn'.ne').mpr hn)
  have hK : k ≤ 2 ^ (n.log2 / d) :=
    (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_right (by decide) hkn)
  let a := (n : ℝ) ^ (d : ℝ)⁻¹
  have hroot : (↑(2 ^ (n.log2 / d) : ℕ) : ℝ) ≤ a := (dyadic hn' hd').1
  have ha : 1 ≤ c * a := by
    rw [mul_comm]
    apply (div_le_iff₀ hc).mp
    exact hk.le.trans ((show (k : ℝ) ≤ ↑(2 ^ (n.log2 / d) : ℕ) by exact_mod_cast hK).trans hroot)
  have hsquare : a * a ≤ (n : ℝ) ^ σ := by
    have he := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ n by exact_mod_cast hn') hs'
    rw [Real.rpow_mul (by positivity), Real.rpow_two, pow_two] at he
    exact he
  calc
    _ ≤ a := hroot
    _ ≤ c * a * a := le_mul_of_one_le_left (by unfold a; positivity) ha
    _ = c * (a * a) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hsquare hc.le

theorem margin (B : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (B : ℝ) * n.log2 ≤ m * n := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((B : ℝ) / m)
  obtain ⟨N, hN⟩ := Growth.polylog_absorbed k 1 1 (by decide)
  refine ⟨2 ^ N, ?_⟩
  intro n hn
  have hn' : n ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2 ^ N) hn).ne'
  have he := hN n.log2 ((Nat.le_log2 hn').mpr hn)
  rw [Nat.div_one, pow_one] at he
  have ht : k * n.log2 ≤ n :=
    (Nat.mul_le_mul_left k (Nat.le_succ _)).trans (he.trans ((Nat.le_log2 hn').mp le_rfl))
  have hbk : (B : ℝ) ≤ m * k := by simpa [mul_comm] using ((div_lt_iff₀ hm).mp hk).le
  calc
    _ ≤ m * k * n.log2 := mul_le_mul_of_nonneg_right hbk (by positivity)
    _ = m * ((k : ℝ) * n.log2) := mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hm.le

end SuperlinearMcsp.Roots
