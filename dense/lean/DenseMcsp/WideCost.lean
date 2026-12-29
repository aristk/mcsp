/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideBound

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The total cost of the wide lookup
-/

namespace DenseMcsp

/-- The exact number of gates of the wide lookup (see `wide_core`). -/
def WCost (w ℓ₁ ℓ₂ q m a d R : ℕ) : ℕ :=
  2 * 2 ^ a + ((2 * w + 1) * ℓ₁ + (2 * w + 1) * ℓ₂ + (2 * w + 1) * ℓ₁ +
        (2 * w + 1) * w + 3 * (2 * w + 1) + (q + m)) * 2 ^ a
        + (Alab w ℓ₁ + Alab w ℓ₂ + Alab w ℓ₁ + (2 * w + 1) * 2 ^ w)
        + Alab w ℓ₁ + Alab w ℓ₂ * ((2 * w + 1) * 2 ^ w)
        + q * (d * (3 * 2 ^ w - 2)) + (q + m) * d * (3 * 2 ^ w - 3) + (q + m) * d + d * R

theorem WCost_cast {w ℓ₁ ℓ₂ q m a d R : ℕ} (hw : 2 ≤ w) (hR : q + m = R + 1) :
    (WCost w ℓ₁ ℓ₂ q m a d R : ℝ) + d =
      ((2 * 2 ^ a + ((2 * w + 1) * ℓ₁ + (2 * w + 1) * ℓ₂ + (2 * w + 1) * ℓ₁ +
        (2 * w + 1) * w + 3 * (2 * w + 1) + (q + m)) * 2 ^ a : ℕ) : ℝ) +
      ((Alab w ℓ₁ + Alab w ℓ₂ + Alab w ℓ₁ + (2 * w + 1) * 2 ^ w
        + Alab w ℓ₁ + Alab w ℓ₂ * ((2 * w + 1) * 2 ^ w) : ℕ) : ℝ) +
      d * ((2 * ((3 * 2 ^ w - 2 : ℕ) : ℝ) + 1) * q + (((3 * 2 ^ w - 2 : ℕ) : ℝ) + 1) * m) := by
  have h3 : 3 ≤ 3 * 2 ^ w := by
    have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  have e1 : ((3 * 2 ^ w - 2 : ℕ) : ℝ) = 3 * 2 ^ w - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((3 * 2 ^ w - 3 : ℕ) : ℝ) = 3 * 2 ^ w - 3 := by
    rw [Nat.cast_sub h3]; push_cast; ring
  have hRR : (R : ℝ) + 1 = q + m := by exact_mod_cast hR.symm
  unfold WCost
  push_cast [e1, e2]
  linear_combination (d : ℝ) * hRR

namespace WP

variable {n w v : ℕ} (h : WP n w v)
include h

theorem r_le : 2 * w + 1 ≤ 2 ^ w := by
  have h1 := h.hsq
  have h2 := h.hnL
  have h3 := h.hw
  nlinarith [Nat.zero_le (w ^ 2)]

theorem T_le : 2 ^ (2 * w) ≤ 2 ^ (wl1 n w v) := by
  apply Nat.pow_le_pow_right (by norm_num)
  have := h.l2_eq; have := h.w_le_l2; omega

theorem X2_le :
    Alab w (wl1 n w v) + Alab w (wl2 n w v) + Alab w (wl1 n w v) + (2 * w + 1) * 2 ^ w +
      Alab w (wl1 n w v) + Alab w (wl2 n w v) * ((2 * w + 1) * 2 ^ w) ≤ 16 * 2 ^ (wl1 n w v) := by
  have hw1 : w ≤ wl1 n w v := by have := h.l2_eq; have := h.w_le_l2; omega
  have a1 := alab_eq hw1
  have a2 := alab_eq h.w_le_l2
  have hT : 2 ^ (wl2 n w v) * 2 ^ (2 * w) = 2 ^ (wl1 n w v) := by
    rw [← pow_add, h.l2_eq]
  have hr : (2 * w + 1) * 2 ^ w ≤ 2 ^ (2 * w) := by
    rw [pow_mul', sq]
    exact Nat.mul_le_mul_right _ h.r_le
  have hTK := h.T_le
  have hc2 : 2 ^ (wl2 n w v) ≤ 2 ^ (wl1 n w v) := by
    apply Nat.pow_le_pow_right (by norm_num); have := h.l2_eq; omega
  have hA2 : Alab w (wl2 n w v) ≤ 3 * 2 ^ (wl2 n w v) := by omega
  have hA1 : Alab w (wl1 n w v) ≤ 3 * 2 ^ (wl1 n w v) := by omega
  have h5 : Alab w (wl2 n w v) * ((2 * w + 1) * 2 ^ w) ≤ (3 * 2 ^ (wl2 n w v)) * 2 ^ (2 * w) :=
    Nat.mul_le_mul hA2 hr
  have h6 : (3 * 2 ^ (wl2 n w v)) * 2 ^ (2 * w) = 3 * 2 ^ (wl1 n w v) := by rw [← hT]; ring
  omega

theorem q_le_B : wqq n w v ≤ 2 ^ (11 * w) := by
  have h1 := h.q_le
  have h2 := h.UU_pos
  nlinarith [Nat.zero_le (wqq n w v)]

theorem m_le_B : wmm n w v ≤ 2 ^ (11 * w) := by
  have h1 := h.m_le
  have h2 := h.VV_pos
  have h3 := h.q_le
  by_contra hcon
  push Not at hcon
  have h4 : (2 ^ (11 * w) + 1) * WVV n w v ≤ wmm n w v * WVV n w v := Nat.mul_le_mul_right _ hcon
  have h5 : 2 ^ (11 * w) * 1 ≤ 2 ^ (11 * w) * WVV n w v := Nat.mul_le_mul_left _ h2
  have : (2 ^ (11 * w) + 1) * WVV n w v = 2 ^ (11 * w) * WVV n w v + WVV n w v := by ring
  omega

theorem B_ge : 5 ≤ 2 ^ (11 * w) := by
  have h1 : 2 ^ 3 ≤ 2 ^ (11 * w) := Nat.pow_le_pow_right (by norm_num) (by have := h.hw; omega)
  omega

theorem prep1_le :
    2 * 2 ^ (11 * w) + ((2 * w + 1) * wl1 n w v + (2 * w + 1) * wl2 n w v + (2 * w + 1) * wl1 n w v +
      (2 * w + 1) * w + 3 * (2 * w + 1) + (wqq n w v + wmm n w v)) * 2 ^ (11 * w) ≤
      (2 ^ (11 * w)) ^ 3 := by
  have hq := h.q_le_B
  have hm := h.m_le_B
  have hB := h.B_ge
  have hl1 : wl1 n w v ≤ n := by have := h.l1_eq; omega
  have hl2 : wl2 n w v ≤ n := by have := h.l2_eq; have := h.l1_eq; omega
  have hr := h.r_le
  have hnL := h.hnL
  have hw : w ≤ n := by have := h.n_ge; omega
  have hsmall : (2 * w + 1) * (wl1 n w v + wl2 n w v + wl1 n w v + w + 3) ≤ 5 * 2 ^ (2 * w) := by
    calc (2 * w + 1) * (wl1 n w v + wl2 n w v + wl1 n w v + w + 3) ≤ 2 ^ w * (5 * n) := by
          apply Nat.mul_le_mul hr; have := h.hw; omega
      _ ≤ 2 ^ w * (5 * 2 ^ w) := Nat.mul_le_mul_left _ (by omega)
      _ = 5 * 2 ^ (2 * w) := by rw [two_mul, pow_add]; ring
  have hB2 : 5 * 2 ^ (2 * w) ≤ 2 ^ (11 * w) := by
    have : 2 ^ 3 * 2 ^ (2 * w) ≤ 2 ^ (11 * w) := by
      rw [← pow_add]; apply Nat.pow_le_pow_right (by norm_num); have := h.hw; omega
    omega
  have hMk : (2 * w + 1) * wl1 n w v + (2 * w + 1) * wl2 n w v + (2 * w + 1) * wl1 n w v +
      (2 * w + 1) * w + 3 * (2 * w + 1) + (wqq n w v + wmm n w v) ≤ 3 * 2 ^ (11 * w) := by
    have : (2 * w + 1) * wl1 n w v + (2 * w + 1) * wl2 n w v + (2 * w + 1) * wl1 n w v +
      (2 * w + 1) * w + 3 * (2 * w + 1) = (2 * w + 1) * (wl1 n w v + wl2 n w v + wl1 n w v + w + 3) := by ring
    omega
  calc _ ≤ 2 * 2 ^ (11 * w) + (3 * 2 ^ (11 * w)) * 2 ^ (11 * w) := by
        have := Nat.mul_le_mul_right (2 ^ (11 * w)) hMk
        omega
    _ ≤ (2 ^ (11 * w)) ^ 3 := by
        generalize 2 ^ (11 * w) = B at *
        have h1 : B * B * 5 ≤ B * B * B := Nat.mul_le_mul_left _ hB
        have h2 : B * 1 ≤ B * B := Nat.mul_le_mul_left _ (by omega)
        have e : B ^ 3 = B * B * B := by ring
        rw [e]
        nlinarith

theorem p1 : 8 * n ^ 2 * (2 ^ (11 * w)) ^ 3 ≤ 2 ^ n := by
  have hn := h.hnL
  have hge := h.n_ge
  calc 8 * n ^ 2 * (2 ^ (11 * w)) ^ 3 ≤ 8 * (2 ^ w) ^ 2 * (2 ^ (11 * w)) ^ 3 := by gcongr
    _ = 2 ^ (35 * w + 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hge

theorem p2 : 64 * n ^ 2 * 2 ^ (wl1 n w v) ≤ 2 ^ n := by
  have hn := h.hnL
  have hl := h.l1_eq
  calc 64 * n ^ 2 * 2 ^ (wl1 n w v) ≤ 64 * (2 ^ w) ^ 2 * 2 ^ (wl1 n w v) := by gcongr
    _ = 2 ^ (6 + 2 * w + wl1 n w v) := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
      congr 1; ring
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem p3 {d : ℕ} (hd : d ≤ 2 ^ (n - 11 * w)) : 4 * n ^ 2 * (d * (3 * 2 ^ w)) ≤ 2 ^ n := by
  have hn := h.hnL
  have hge := h.n_ge
  have hL := h.L_ge
  have e : 2 ^ n = (2 ^ w) ^ 11 * 2 ^ (n - 11 * w) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [e]
  generalize 2 ^ w = X at *
  generalize 2 ^ (n - 11 * w) = Y at *
  have hX : 2 ^ 128 ≤ X := hL
  have hX8 : 12 ≤ X ^ 8 := by
    calc 12 ≤ 2 ^ 128 := by norm_num
      _ ≤ X := hX
      _ ≤ X ^ 8 := Nat.le_self_pow (by norm_num) X
  calc 4 * n ^ 2 * (d * (3 * X)) ≤ 4 * X ^ 2 * (Y * (3 * X)) := by gcongr
    _ = (12 * X ^ 3) * Y := by ring
    _ ≤ (X ^ 8 * X ^ 3) * Y := by gcongr
    _ = X ^ 11 * Y := by ring

theorem m_pos : 1 ≤ wmm n w v := by
  have h1 := h.m_ge
  have h2 := h.q_mul
  have h3 := h.hWd
  have h4 := h.hw
  have hU := h.UU_pos
  have h5 : 1 ≤ 2 ^ (11 * w) := Nat.one_le_two_pow
  by_contra hcon
  have hm0 : wmm n w v = 0 := by omega
  rw [hm0] at h1
  simp only [zero_mul, Nat.le_zero] at h1
  have h6 : 2 ^ (11 * w) ≤ wqq n w v * WUU n w v := by omega
  have h7 : 2 ≤ 2 ^ v := by omega
  have h8 : wqq n w v * WUU n w v * 2 ≤ wqq n w v * WUU n w v * 2 ^ v := Nat.mul_le_mul_left _ h7
  omega

theorem wide_cost_le {d : ℕ} (hd : d ≤ 2 ^ (n - 11 * w)) :
    (WCost w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v) (11 * w) d (wqq n w v + wmm n w v - 1) : ℝ) ≤
      d * ((2 : ℝ) ^ (11 * w) / n) * (1 + ((w : ℝ) + v + 10) / n) + 2 ^ n / (n : ℝ) ^ 2 := by
  have hm1 := h.m_pos
  have hR : wqq n w v + wmm n w v = (wqq n w v + wmm n w v - 1) + 1 := by omega
  have hcast := WCost_cast (w := w) (q := wqq n w v) (m := wmm n w v)
    (R := wqq n w v + wmm n w v - 1) (ℓ₁ := wl1 n w v) (ℓ₂ := wl2 n w v) (a := 11 * w) (d := d)
    (by have := h.hw; omega) hR
  have hmain := h.main_nat
  have hp1 := h.p1
  have hp2 := h.p2
  have hp3 := h.p3 hd
  have hP2 := h.PP_add
  have hX2 := h.X2_le
  have hpre := h.prep1_le
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by have := h.n_ge; omega
    exact_mod_cast this
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  -- real versions
  have r1 : ((2 : ℝ) ^ (11 * w)) ^ 3 ≤ 2 ^ n / (8 * (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : ((8 * n ^ 2 * (2 ^ (11 * w)) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hp1
    push_cast at this; linarith
  have r2 : 16 * (2 : ℝ) ^ (wl1 n w v) ≤ 2 ^ n / (4 * (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : ((64 * n ^ 2 * 2 ^ (wl1 n w v) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hp2
    push_cast at this; linarith
  have r3 : (d : ℝ) * (3 * 2 ^ w) ≤ 2 ^ n / (4 * (n : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have : ((4 * n ^ 2 * (d * (3 * 2 ^ w)) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hp3
    push_cast at this; linarith
  have hpreR : ((2 * 2 ^ (11 * w) + ((2 * w + 1) * wl1 n w v + (2 * w + 1) * wl2 n w v +
      (2 * w + 1) * wl1 n w v + (2 * w + 1) * w + 3 * (2 * w + 1) + (wqq n w v + wmm n w v)) *
      2 ^ (11 * w) : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (11 * w)) ^ 3 := by exact_mod_cast hpre
  have hX2R : ((Alab w (wl1 n w v) + Alab w (wl2 n w v) + Alab w (wl1 n w v) + (2 * w + 1) * 2 ^ w +
      Alab w (wl1 n w v) + Alab w (wl2 n w v) * ((2 * w + 1) * 2 ^ w) : ℕ) : ℝ) ≤
      16 * 2 ^ (wl1 n w v) := by exact_mod_cast hX2
  have hP2R : ((WPP w : ℕ) : ℝ) + 2 = 3 * 2 ^ w := by exact_mod_cast hP2
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have e8 : (2 : ℝ) ^ n / (8 * (n : ℝ) ^ 2) + 2 ^ n / (4 * (n : ℝ) ^ 2) + 2 ^ n / (4 * (n : ℝ) ^ 2) ≤
      2 ^ n / (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ^ n / (8 * (n : ℝ) ^ 2) + 2 ^ n / (4 * (n : ℝ) ^ 2) + 2 ^ n / (4 * (n : ℝ) ^ 2) =
        (5 / 8) * (2 ^ n / (n : ℝ) ^ 2) := by field_simp; ring
    rw [this]
    have : 0 ≤ (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by positivity
    linarith
  have hmainR := hmain
  push_cast at hmainR
  have hPP : ((3 * 2 ^ w - 2 : ℕ) : ℝ) = (WPP w : ℝ) := rfl
  rw [hPP] at hcast
  have hdm : (d : ℝ) * (((2 * (WPP w : ℝ) + 1) * wqq n w v + ((WPP w : ℝ) + 1) * wmm n w v)) ≤
      d * (((2 : ℝ) ^ (11 * w) / n) * (1 + ((w : ℝ) + v + 10) / n) + ((WPP w : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hmainR hd0
  have hd1 : (1 : ℝ) ≤ d ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · right; exact h0
    · left; exact_mod_cast h0
  nlinarith [hcast, hpreR, hX2R, hdm, r1, r2, r3, hP2R, e8]

end WP

end DenseMcsp
