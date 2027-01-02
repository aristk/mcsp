/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Claims
import SuperlinearMcsp.AppBWitnessMod2

/-!
# Exact parameters of the column-major restriction
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Claims (lam)

set_option exponentiation.threshold 300

def wordCount (n : ℕ) (m : ℝ) :=
  2 ^ (⌊lam*m*(2:ℝ)^n/n⌋₊).log2

def wordWidth (n : ℕ) (m : ℝ) :=
  ⌊(1-3*lam)*m*(2:ℝ)^n/wordCount n m⌋₊

def fillerLength (n : ℕ) (c m : ℝ) :=
  ⌊(c-m)*(2:ℝ)^n⌋₊

theorem no_filler {c : ℝ} (hc : c ≤ 1/2) (n : ℕ) :
    fillerLength n c (min c (1-c)) = 0 := by
  simp [fillerLength, min_eq_left (show c ≤ 1-c by linarith)]

set_option maxRecDepth 4096 in
/-- Exact substitution at c = 1/2, including both floors. -/
theorem half_parameters {n : ℕ} (hn : 273 + Nat.clog 2 n ≤ n) :
    let r := Nat.clog 2 n
    wordCount n (1/2) = 2^(n-273-r) ∧
    wordWidth n (1/2) = (2^272-3)*2^r ∧
    fillerLength n (1/2) (1/2) = 0 ∧
    2*(2^(n-273-r)*((2^272-3)*2^r)) + 3*2^(n-272) = 2^n := by
  let r := Nat.clog 2 n
  let j := n-273-r
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : n = j+273+r := by dsimp [j,r]; omega
  have hN : (2:ℝ)^n = 2^j * 2^273 * 2^r := by rw [he,pow_add,pow_add]
  have hr : 0 < r := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hlo : (n : ℝ) ≤ 2^r := by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have hhi : (2:ℝ)^r < 2*n := by
    have e : (2:ℝ)^(r-1) < n := by
      exact_mod_cast Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
    rw [show r = r-1+1 by omega,pow_succ]
    linarith
  let R : ℝ := lam*(1/2)*(2:ℝ)^n/n
  have hR : R = (2:ℝ)^j*2^r/n := by
    dsimp [R]
    rw [lam,hN]
    ring
  have hL : 2^j ≤ ⌊R⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_pow,Nat.cast_ofNat,hR]
    exact (le_div_iff₀ hn').mpr (mul_le_mul_of_nonneg_left hlo (by positivity))
  have hU : ⌊R⌋₊ < 2^(j+1) := by
    apply Nat.floor_lt (by rw [hR]; positivity) |>.mpr
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ,hR]
    apply (div_lt_iff₀ hn').mpr
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left hhi (by positivity)
  have hc : wordCount n (1/2) = 2^j := by
    have hl := (Nat.log2_eq_iff (by have := Nat.two_pow_pos j; omega : ⌊R⌋₊ ≠ 0)).mpr ⟨hL,hU⟩
    exact congrArg (fun t ↦ 2^t) hl
  refine ⟨hc,?_,by simp [fillerLength],?_⟩
  · rw [wordWidth,hc]
    have eq : (1-3*lam)*(1/2)*(2:ℝ)^n/(2^j : ℕ) = (((2^272-3)*2^r : ℕ) : ℝ) := by
      rw [hN,lam,Nat.cast_mul,Nat.cast_sub (by decide : 3 ≤ 2^272)]
      push_cast
      field_simp
      ring
    rw [eq,Nat.floor_natCast]
  · rw [two_mul]
    exact AppB.half_threshold_layout hn

end SuperlinearMcsp.Shallow
