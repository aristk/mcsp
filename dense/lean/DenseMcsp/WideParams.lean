/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideCount
import DenseMcsp.WideReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Parameters of the wide lookup (natural numbers)
-/

namespace DenseMcsp

open scoped Classical

/-- Facts about `n`, `w = ⌈log n⌉`, `v = ⌈log w⌉` used by the construction. -/
structure WP (n w v : ℕ) : Prop where
  hw : 128 ≤ w
  hnL : n ≤ 2 ^ w
  hsq : w ^ 2 * 2 ^ 20 ≤ n
  hv16 : 16 * v ≤ w
  hWd : w ≤ 2 ^ v

def WPP (w : ℕ) : ℕ := 3 * 2 ^ w - 2
def WEE (w : ℕ) : ℕ := 4 * 2 ^ w - 2 * w - 4
def wl1 (n w v : ℕ) : ℕ := n - 2 * w - v - 6
def wl2 (n w v : ℕ) : ℕ := wl1 n w v - 2 * w
def WFF (w x : ℕ) : ℕ := WPP w * x - WEE w
def WUU (n w v : ℕ) : ℕ := WFF w (wl1 n w v) + WFF w (wl2 n w v)
def WVV (n w v : ℕ) : ℕ := WFF w (wl1 n w v + w)
def wqq (n w v : ℕ) : ℕ := 2 ^ (11 * w) / (2 ^ v * WUU n w v)
def wmm (n w v : ℕ) : ℕ := (2 ^ (11 * w) - wqq n w v * WUU n w v + WVV n w v - 1) / WVV n w v

namespace WP

variable {n w v : ℕ} (h : WP n w v)
include h

theorem w_lt : w < 2 ^ w := Nat.lt_two_pow_self

theorem n_ge : 35 * w + 3 ≤ n := by
  have h1 := h.hsq
  have h2 := h.hw
  nlinarith [Nat.zero_le (w ^ 2)]

theorem v_le : v ≤ w := by have := h.hv16; omega

theorem l1_eq : wl1 n w v + 2 * w + v + 6 = n := by
  have := h.n_ge; have := h.v_le; have := h.hw; unfold wl1; omega

theorem l2_eq : wl2 n w v + 2 * w = wl1 n w v := by
  have := h.n_ge; have := h.v_le; have := h.hw; have := h.l1_eq; unfold wl2; omega

theorem w_le_l2 : w ≤ wl2 n w v := by
  have := h.n_ge; have := h.hv16; have := h.hw; have := h.l1_eq; have := h.l2_eq; omega

theorem EE_le : WEE w + 2 * w + 4 = 4 * 2 ^ w := by
  have := h.w_lt; have := h.hw
  unfold WEE
  have : 2 * w + 4 ≤ 4 * 2 ^ w := by omega
  omega

theorem PP_add : WPP w + 2 = 3 * 2 ^ w := by
  have := h.w_lt; have := h.hw; unfold WPP; omega

theorem FF_add {x : ℕ} (hx : w ≤ x) : WFF w x + WEE w = WPP w * x := by
  have := card_seg hx
  have e : (3 * 2 ^ w - 2) * x = WPP w * x := rfl
  have e2 : (4 * 2 ^ w - 2 * w - 4) = WEE w := rfl
  unfold WFF
  have h1 : WEE w ≤ WPP w * x := by omega
  omega

theorem L_ge : 2 ^ 128 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h.hw

theorem FF_pos {x : ℕ} (hx : w ≤ x) : 0 < WFF w x := by
  have h1 := h.FF_add hx
  have h2 := h.EE_le
  have h3 := h.PP_add
  have h4 := h.L_ge
  have h5 := h.hw
  have h6 : WPP w * w ≤ WPP w * x := Nat.mul_le_mul_left _ hx
  have h7 : 2 * WPP w ≤ WPP w * w := by nlinarith [Nat.zero_le (WPP w)]
  have h8 : 2 ≤ 2 ^ w := by
    calc 2 ≤ 2 ^ 128 := by norm_num
      _ ≤ 2 ^ w := h4
  omega

theorem FF_le {x : ℕ} (hx : w ≤ x) : WFF w x ≤ WPP w * x := by
  have := h.FF_add hx; omega

theorem UU_pos : 0 < WUU n w v := by
  have := h.FF_pos (le_trans (le_trans (le_refl w) h.w_le_l2) le_rfl : w ≤ wl2 n w v)
  have h2 := h.FF_pos (le_trans h.w_le_l2 (by have := h.l2_eq; omega) : w ≤ wl1 n w v)
  unfold WUU; omega

theorem VV_pos : 0 < WVV n w v := h.FF_pos (by omega)

theorem UU_le : WUU n w v ≤ 2 * (WPP w * n) := by
  have h1 := h.FF_le h.w_le_l2
  have h2 := h.FF_le (le_trans h.w_le_l2 (by have := h.l2_eq; omega) : w ≤ wl1 n w v)
  have h3 : WPP w * wl2 n w v ≤ WPP w * n := Nat.mul_le_mul_left _ (by have := h.l2_eq; have := h.l1_eq; omega)
  have h4 : WPP w * wl1 n w v ≤ WPP w * n := Nat.mul_le_mul_left _ (by have := h.l1_eq; omega)
  unfold WUU; omega

theorem q_mul : wqq n w v * WUU n w v * 2 ^ v ≤ 2 ^ (11 * w) := by
  have := Nat.div_mul_le_self (2 ^ (11 * w)) (2 ^ v * WUU n w v)
  unfold wqq
  calc 2 ^ (11 * w) / (2 ^ v * WUU n w v) * WUU n w v * 2 ^ v
      = 2 ^ (11 * w) / (2 ^ v * WUU n w v) * (2 ^ v * WUU n w v) := by ring
    _ ≤ _ := this

theorem q_le : wqq n w v * WUU n w v ≤ 2 ^ (11 * w) := by
  have := h.q_mul
  have h1 : 1 ≤ 2 ^ v := Nat.one_le_two_pow
  nlinarith [Nat.zero_le (wqq n w v * WUU n w v)]

theorem m_le : wmm n w v * WVV n w v ≤ 2 ^ (11 * w) - wqq n w v * WUU n w v + WVV n w v - 1 := by
  unfold wmm
  exact Nat.div_mul_le_self _ _

theorem m_ge : 2 ^ (11 * w) - wqq n w v * WUU n w v ≤ wmm n w v * WVV n w v := by
  have hV := h.VV_pos
  have hq := h.q_le
  unfold wmm
  generalize 2 ^ (11 * w) - wqq n w v * WUU n w v = X
  generalize WVV n w v = Y at *
  have h1 := Nat.div_add_mod (X + Y - 1) Y
  have h2 := Nat.mod_lt (X + Y - 1) hV
  have h3 := Nat.mul_comm Y ((X + Y - 1) / Y)
  generalize (X + Y - 1) / Y = q' at *
  generalize (X + Y - 1) % Y = r' at *
  generalize Y * q' = z at *
  generalize q' * Y = z' at *
  omega

end WP

end DenseMcsp
