/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowScale

/-!
# Using the reserved fraction of the table at the two floors
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Shallow
open Claims (lam lam_pos)

set_option exponentiation.threshold 300
set_option maxRecDepth 4096

variable {n w g k M Z : ℕ} {c m : ℝ}

theorem enough_columns (hw : (w:ℝ) ≤ 2*n/lam) (hg : 2^276 ≤ g) : 4*w ≤ g*n := by
  have hw' : w ≤ 2^273*n := by
    have e : 2*(n:ℝ)/lam = (2:ℝ)^273*n := by rw [lam]; ring
    exact_mod_cast hw.trans_eq e
  calc
    _ ≤ 4*(2^273*n) := Nat.mul_le_mul_left 4 hw'
    _ = (4*2^273)*n := (Nat.mul_assoc ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (le_trans (by decide : 4*2^273 ≤ 2^276) hg)

theorem volume (hk : 0 < k) (hm : 0 < m)
    (hw : w = ⌊(1-3*lam)*m*(2:ℝ)^n/k⌋₊) : (k : ℝ)*w ≤ m*(2:ℝ)^n := by
  have hl : 0 ≤ 1 - 3*lam := by linarith [Claims.small]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw' : (w:ℝ) ≤ (1-3*lam)*m*(2:ℝ)^n/k := by
    rw [hw]
    exact Nat.floor_le (by positivity)
  rw [mul_comm]
  apply le_trans ((le_div_iff₀ hk').mp hw')
  rw [mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by linarith [lam_pos])

theorem allowance (hn : 2 ≤ n)
    (hM : (M : ℝ) ≤ (c-3*lam*m)*(2:ℝ)^n)
    (hk : (k : ℝ) ≤ lam*m*(2:ℝ)^n/n)
    (ho : 42*(n.log2:ℝ)*2^n/n ≤ lam*m*2^n) :
    (M : ℝ) + 2*k*n + 42*(n.log2:ℝ)*2^n/n ≤ c*2^n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have := (le_div_iff₀ hn').mp hk
  linarith

theorem floor_cost (hn : 2 ≤ n)
    (ha : (M : ℝ) + 2*k*n + 42*(n.log2:ℝ)*2^n/n ≤ c*2^n)
    (hc : Z*n^2 ≤ M*n+2*k*n^2+42*n.log2*2^n) : Z ≤ lower n c := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply Nat.le_floor
  apply (le_div_iff₀ hn').mpr
  apply le_of_mul_le_mul_right _ hn'
  have hc' : (Z:ℝ)*n^2 ≤ (M:ℝ)*n+2*k*n^2+42*(n.log2:ℝ)*2^n := by exact_mod_cast hc
  have hh := mul_le_mul_of_nonneg_right ha hn'.le
  rw [add_mul,div_mul_cancel₀ _ hn'.ne'] at hh
  linarith only [hc',hh]

end SuperlinearMcsp.RowClass
