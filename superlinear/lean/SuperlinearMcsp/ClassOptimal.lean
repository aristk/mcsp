/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassScale

/-!
# A matching integer lower bound on the universal depth
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Claims (lam)
open Shallow

set_option maxRecDepth 4096

variable {n M D : ℕ} {c m : ℝ}

/-- Losing a final partial word and rounding the filler consumes less than
a quarter of the target number of independent bits. -/
theorem Shape.data_lower (u : Shape n c m) (hn : 64 ≤ n) (hm : 0 < m) (hmc : m ≤ c) :
    3*c*2^n < 4*((2^u.h*u.w+u.F:ℕ):ℝ) := by
  let k := (2^u.h:ℕ)
  let N := (2:ℝ)^n
  have hk : (1:ℝ) ≤ k := by exact_mod_cast Nat.two_pow_pos u.h
  have hk' : 0 < (k:ℝ) := by linarith
  have hwide : 64 ≤ u.w :=
    hn.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans u.wide)
  have ht : (k:ℝ)*64 ≤ m*N := by
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hwide : (64:ℝ) ≤ u.w) hk'.le).trans u.size
  have hw : u.w = ⌊(1-3*lam)*m*N/k⌋₊ := by rw [u.width,wordWidth,← u.rows]
  have hw' : (1-3*lam)*m*N < (u.w+1:ℝ)*k := by
    apply (div_lt_iff₀ hk').mp
    rw [hw]
    exact Nat.lt_floor_add_one _
  have he : (c-m)*N < (u.F:ℝ)+1 := by rw [u.tail]; exact Nat.lt_floor_add_one _
  have hc : m*N ≤ c*N := mul_le_mul_of_nonneg_right hmc (by dsimp [N]; positivity)
  have hl := mul_le_mul_of_nonneg_right Claims.small (by dsimp [N]; positivity : 0 ≤ m*N)
  rw [Nat.cast_add,Nat.cast_mul]
  change 3*c*N < 4*((k:ℝ)*u.w+u.F)
  linarith only [hk,ht,hw',he,hc,hl]

/-- At these lengths a formula has fewer than 1.5 log₂ n description
bits per leaf, including the gates. -/
theorem optimal (hn : 1024 ≤ n) (hc : 0 < c)
    (hvol : 3*c*(2:ℝ)^n < 4*M)
    (hcard : 2^M ≤ (16*(n+2))^(2^D)) : limit n c ≤ D+11 := by
  have hnR : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hsize : (16*((n:ℝ)+2))^2 ≤ (n:ℝ)^3 := by
    calc
      _ ≤ (32*(n:ℝ))^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 1024*(n:ℝ)^2 := by ring
      _ ≤ (n:ℝ)*n^2 := mul_le_mul_of_nonneg_right hnR (by positivity)
      _ = _ := by ring
  have hs : 2*Real.log (16*((n:ℝ)+2)) ≤ 3*Real.log n := by
    have hh := Real.log_le_log (by positivity) hsize
    rw [Real.log_pow,Real.log_pow] at hh
    simpa using hh
  have he : (2:ℝ)^M ≤ (16*((n:ℝ)+2))^(2^D) := by exact_mod_cast hcard
  have hr := Real.log_le_log (by positivity) he
  rw [Real.log_pow,Real.log_pow] at hr
  push_cast at hr
  let L := Real.log n / Real.log 2
  have hL : 0 < L := div_pos hlogn hlog2
  have hbound : c*(2:ℝ)^n/L < 2^(D+1) := by
    apply (div_lt_iff₀ hL).mpr
    dsimp [L]
    rw [pow_succ, ← mul_div_assoc]
    apply (lt_div_iff₀ hlog2).mpr
    linarith only [mul_lt_mul_of_pos_right hvol hlog2,hr,
      mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^D)]
  have hh := Real.log_lt_log (by positivity) hbound
  rw [Real.log_pow] at hh
  apply Nat.add_le_add_right
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega : D+1 ≠ 0)).mpr ((div_lt_iff₀ hlog2).mpr hh))

end SuperlinearMcsp.RowClass
