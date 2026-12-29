/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Tactic

set_option linter.unusedSectionVars false

/-!
# Number of stages in Lemma 9
-/

namespace DenseMcsp

/-- The number of stages: at least one, and enough to reduce the dimension from `R` to `κ'`. -/
def Tpar (R κ' m : ℕ) : ℕ := max 1 ((R - κ' + m - 1) / m)

theorem Tpar_pos (R κ' m : ℕ) : 0 < Tpar R κ' m := lt_max_of_lt_left Nat.one_pos

theorem Tpar_covers {R κ' m : ℕ} (hm : 0 < m) : R ≤ κ' + Tpar R κ' m * m := by
  unfold Tpar
  have hq := Nat.div_add_mod (R - κ' + m - 1) m
  have hr := Nat.mod_lt (R - κ' + m - 1) hm
  have h1 : (R - κ' + m - 1) / m * m ≤ max 1 ((R - κ' + m - 1) / m) * m :=
    Nat.mul_le_mul_right m (le_max_right _ _)
  rw [mul_comm] at hq
  omega

theorem Tpar_mul_le {R κ' m : ℕ} (hm : 0 < m) : Tpar R κ' m * m ≤ R + m := by
  unfold Tpar
  rcases le_total 1 ((R - κ' + m - 1) / m) with h | h
  · rw [max_eq_right h]
    have := Nat.div_mul_le_self (R - κ' + m - 1) m
    omega
  · rw [max_eq_left h]; omega

theorem Tpar_le {R κ' m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hR : R ≤ k * m) : Tpar R κ' m ≤ k := by
  unfold Tpar
  refine max_le hk ?_
  have : (R - κ' + m - 1) / m < k + 1 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have e : (k + 1) * m = k * m + m := by ring
    have := Nat.sub_le R κ'
    omega
  omega

end DenseMcsp
