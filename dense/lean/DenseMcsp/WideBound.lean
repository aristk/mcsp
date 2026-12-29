/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideParams

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The main term of the cost of the wide lookup
-/

namespace DenseMcsp

namespace WP

variable {n w v : ℕ} (h : WP n w v)
include h

theorem EE_P : 5 * WEE w ≤ 7 * WPP w := by
  have h1 := h.EE_le
  have h2 := h.PP_add
  have h3 := h.w_lt
  omega

theorem main_nat :
    ((2 * WPP w + 1) * wqq n w v + (WPP w + 1) * wmm n w v : ℕ) ≤
      ((2 : ℝ) ^ (11 * w) / n) * (1 + ((w : ℝ) + v + 10) / n) + (WPP w + 1) := by
  have hw := h.hw
  have hP2 := h.PP_add
  have hLn := h.hnL
  have hl1 := h.l1_eq
  have hl2 := h.l2_eq
  have hEP := h.EE_P
  have hsq := h.hsq
  have hv16 := h.hv16
  have hPpos : 0 < WPP w := by have := h.w_lt; omega
  have hPR : (0 : ℝ) < WPP w := by exact_mod_cast hPpos
  set P : ℝ := (WPP w : ℝ) with hP
  set E : ℝ := (WEE w : ℝ) with hE
  have hnR : (20 : ℝ) ≤ n := by
    have : 20 ≤ n := by have := h.n_ge; omega
    exact_mod_cast this
  have hPn : 3 * (n : ℝ) - 2 ≤ P := by
    have h1 : (n : ℝ) ≤ 2 ^ w := by exact_mod_cast hLn
    have h2 : (WPP w : ℝ) + 2 = 3 * 2 ^ w := by exact_mod_cast hP2
    linarith
  have hEP' : 5 * E ≤ 7 * P := by rw [hP, hE]; exact_mod_cast hEP
  have hE0 : 0 ≤ E := by positivity
  set x0 : ℝ := (w : ℝ) + v + 6 + E / P with hx0
  have hEP1 : E / P ≤ 1.4 := by
    rw [div_le_iff₀ hPR]; linarith
  have hEP0 : 0 ≤ E / P := by positivity
  have hv : (16 : ℝ) * v ≤ w := by exact_mod_cast hv16
  have hw1 : (128 : ℝ) ≤ w := by exact_mod_cast hw
  have hsqR : (w : ℝ) ^ 2 * 2 ^ 20 ≤ n := by exact_mod_cast hsq
  have hx1 : x0 + 2 * w ≤ 4 * w := by rw [hx0]; linarith
  have hx1' : 0 ≤ x0 + 2 * w := by rw [hx0]; positivity
  have hsm : (x0 + 2 * w) ^ 2 + 0.51 * (x0 + 2 * w) ≤ n / 10 := by
    have h1 : (x0 + 2 * w) ^ 2 ≤ (4 * w) ^ 2 := by nlinarith
    have h2 : (2 : ℝ) ^ 20 = 1048576 := by norm_num
    rw [h2] at hsqR
    nlinarith
  have hl1R : ((wl1 n w v : ℕ) : ℝ) + 2 * w + v + 6 = n := by exact_mod_cast hl1
  have hl2R : ((wl2 n w v : ℕ) : ℝ) + 2 * w = wl1 n w v := by exact_mod_cast hl2
  have hFl1 : ((WFF w (wl1 n w v) : ℕ) : ℝ) + E = P * (wl1 n w v) := by
    rw [hP, hE]; exact_mod_cast h.FF_add (le_trans h.w_le_l2 (by omega) : w ≤ wl1 n w v)
  have hFl2 : ((WFF w (wl2 n w v) : ℕ) : ℝ) + E = P * (wl2 n w v) := by
    rw [hP, hE]; exact_mod_cast h.FF_add h.w_le_l2
  have hFl3 : ((WFF w (wl1 n w v + w) : ℕ) : ℝ) + E = P * (((wl1 n w v : ℕ) : ℝ) + w) := by
    have := h.FF_add (by omega : w ≤ wl1 n w v + w)
    have h' : ((WFF w (wl1 n w v + w) : ℕ) : ℝ) + (WEE w : ℝ) = (WPP w : ℝ) * ((wl1 n w v + w : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    exact h'
  have e1 : ((wl1 n w v : ℕ) : ℝ) = n - 2 * w - v - 6 := by linarith
  have e2 : ((wl2 n w v : ℕ) : ℝ) = n - 4 * w - v - 6 := by linarith
  rw [e1] at hFl1 hFl3
  rw [e2] at hFl2
  have hEPeq : P * (E / P) = E := by field_simp
  have hU : ((WUU n w v : ℕ) : ℝ) = 2 * P * (n - (x0 + 2 * w)) := by
    unfold WUU
    push_cast
    rw [hx0]
    linear_combination hFl1 + hFl2 + 2 * hEPeq
  have hV : ((WVV n w v : ℕ) : ℝ) = P * (n - x0) := by
    unfold WVV
    rw [hx0]
    linear_combination hFl3 + hEPeq
  have hqU : ((wqq n w v : ℕ) : ℝ) * (WUU n w v : ℕ) * 2 ^ v ≤ 2 ^ (11 * w) := by
    exact_mod_cast h.q_mul
  have hmV : ((wmm n w v : ℕ) : ℝ) * (WVV n w v : ℕ) ≤
      2 ^ (11 * w) - ((wqq n w v : ℕ) : ℝ) * (WUU n w v : ℕ) + (WVV n w v : ℕ) := by
    have h1 := h.m_le
    have h2 := h.q_le
    have h3 := h.VV_pos
    have h4 : wmm n w v * WVV n w v + 1 + wqq n w v * WUU n w v ≤ 2 ^ (11 * w) + WVV n w v := by omega
    have h5 : ((wmm n w v * WVV n w v + 1 + wqq n w v * WUU n w v : ℕ) : ℝ) ≤
        ((2 ^ (11 * w) + WVV n w v : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at h5
    linarith
  have hWd1 : (1 : ℝ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
  have hWd : (w : ℝ) ≤ 2 ^ v := by exact_mod_cast h.hWd
  have hc : x0 + 2.51 ≤ (w : ℝ) + v + 10 := by rw [hx0]; linarith
  have key := main_real (n := (n : ℝ)) (w := (w : ℝ)) (P := P) (U := (WUU n w v : ℕ))
    (V := (WVV n w v : ℕ)) (B := (2 : ℝ) ^ (11 * w)) (Wd := (2 : ℝ) ^ v)
    (q := (wqq n w v : ℕ)) (m := (wmm n w v : ℕ)) (x0 := x0) (c := (w : ℝ) + v + 10) hnR hPn
    (by rw [hx0]; positivity) (by positivity) hsm hU hV (by positivity) (by positivity) hWd1 hqU
    hmV hWd hc
  push_cast
  exact key

end WP

end DenseMcsp
