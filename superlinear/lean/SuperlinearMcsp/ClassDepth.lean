/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowScale

/-!
# Converting the shared gate budget into a depth bound
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

/-- The gap to the formula-counting lower bound is at most eleven levels. -/
def limit (n : ℕ) (c : ℝ) : ℕ :=
  ⌊Real.log (c * (2:ℝ)^n / (Real.log (n:ℝ) / Real.log 2)) / Real.log 2⌋₊+11

theorem depth_le {n g J t s a : ℕ} {c : ℝ} (hn : 2 ≤ n) (hl : n.log2 < 4*g)
    (ht : g*2^t ≤ 2*n) (hs : 2^s ≤ 2*J) (hc : 0 < c)
    (hj : 2^a*J ≤ Shallow.lower n c) : t+s+7+a ≤ limit n c := by
  let L := Real.log (n:ℝ)/Real.log 2
  let Q := c*(2:ℝ)^n/L
  let A := t+s+7+a
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := div_pos (Real.log_pos hn') h₂
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hl' : L ≤ 4*(g:ℝ) := by
    have hu : (n:ℝ) < 2^(4*g) := by
      exact_mod_cast (Nat.log2_lt (by omega : n ≠ 0)).mp hl
    have hlog := Real.log_le_log (by linarith) hu.le
    rw [Real.log_pow] at hlog
    exact (div_le_iff₀ h₂).mpr (by simpa using hlog)
  have hmass : 2^A*(4*g) ≤ 2^11*(2^a*J*n) := by
    calc
      _ = 2^9*2^a*2^s*(g*2^t) := by dsimp [A]; rw [pow_add,pow_add,pow_add]; ring
      _ ≤ 2^9*2^a*(2*J)*(2*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) ht
      _ = _ := by ring
  have hj' : ((2^a*J:ℕ):ℝ) ≤ c*2^n/n :=
    le_trans (Nat.cast_le.mpr hj) (Nat.floor_le (by positivity))
  have hs' := (le_div_iff₀ (by linarith : 0 < (n:ℝ))).mp hj'
  have hbound : (2:ℝ)^A ≤ 2^11*Q := by
    dsimp [Q]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hL).mpr
    calc
      _ ≤ (2:ℝ)^A*(4*g) := mul_le_mul_of_nonneg_left hl' (by positivity)
      _ ≤ (2:ℝ)^11*(((2^a*J:ℕ):ℝ)*n) := by exact_mod_cast hmass
      _ ≤ _ := mul_le_mul_of_nonneg_left hs' (by positivity)
  have he := Real.log_le_log (by positivity) hbound
  rw [Real.log_mul (by positivity) hQ.ne',Real.log_pow,Real.log_pow] at he
  change A ≤ ⌊Real.log Q/Real.log 2⌋₊+11
  by_cases hp : A ≤ 11
  · omega
  apply Nat.sub_le_iff_le_add.mp
  apply Nat.le_floor
  rw [Nat.cast_sub (by omega)]
  apply (le_div_iff₀ h₂).mpr
  linarith

end SuperlinearMcsp.RowClass
