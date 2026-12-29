/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Tactic

set_option linter.unusedSectionVars false

/-!
# Real inequalities for the cost of the wide lookup
-/

namespace DenseMcsp

/-- `(P+1)/(P(n-x)) ≤ (1/n)(1 + (x + 0.51)/n)` for `P ≥ 3n - 2`. -/
theorem coef_le {n P x : ℝ} (hn : 20 ≤ n) (hP : 3 * n - 2 ≤ P) (hx0 : 0 ≤ x)
    (hx : x ^ 2 + 0.51 * x ≤ n / 10) :
    (P + 1) / (P * (n - x)) ≤ (1 / n) * (1 + (x + 0.51) / n) := by
  have hn0 : 0 < n := by linarith
  have hP0 : 0 < P := by linarith
  have hxx : x ^ 2 ≤ n / 10 := le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hx0)) hx
  have hxn : x < n := by nlinarith only [hn, hxx]
  have hnx : 0 < n - x := by linarith
  rw [div_le_iff₀ (by positivity)]
  have e : (1 / n) * (1 + (x + 0.51) / n) * (P * (n - x)) =
      P * (n - x) * (n + x + 0.51) / n ^ 2 := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hP0.le (sub_nonneg.2 hx), mul_nonneg (sub_nonneg.2 hP) hn0.le]

theorem main_real {n w P U V B Wd q m x0 c : ℝ} (hn : 20 ≤ n) (hP : 3 * n - 2 ≤ P)
    (hx0 : 0 ≤ x0) (hw0 : 0 ≤ w)
    (hsm : (x0 + 2 * w) ^ 2 + 0.51 * (x0 + 2 * w) ≤ n / 10)
    (hU : U = 2 * P * (n - (x0 + 2 * w))) (hV : V = P * (n - x0))
    (hq0 : 0 ≤ q) (hm0 : 0 ≤ m) (hWd1 : 1 ≤ Wd) (hqU : q * U * Wd ≤ B)
    (hmV : m * V ≤ B - q * U + V) (hWd : w ≤ Wd) (hc : x0 + 2.51 ≤ c) :
    (2 * P + 1) * q + (P + 1) * m ≤ (B / n) * (1 + c / n) + (P + 1) := by
  have hn0 : 0 < n := by linarith
  have hP0 : 0 < P := by linarith
  have hx1 : 0 ≤ x0 + 2 * w := by linarith
  have hx0' : x0 ^ 2 + 0.51 * x0 ≤ n / 10 := by nlinarith
  have hx1n : x0 + 2 * w < n := by nlinarith
  have hx0n : x0 < n := by linarith
  have hUpos : 0 < U := by rw [hU]; exact mul_pos (by linarith) (by linarith)
  have hVpos : 0 < V := by rw [hV]; exact mul_pos hP0 (by linarith)
  set C0 : ℝ := (1 / n) * (1 + (x0 + 0.51) / n) with hC0
  set C1 : ℝ := (1 / n) * (1 + (x0 + 2 * w + 0.51) / n) with hC1
  have k1 := coef_le hn hP hx1 hsm
  have k0 := coef_le hn hP hx0 hx0'
  have k1' : P + 1 ≤ C1 * (P * (n - (x0 + 2 * w))) := by
    have := (div_le_iff₀ (mul_pos hP0 (by linarith : 0 < n - (x0 + 2 * w)))).1 k1
    exact this
  have k0' : (P + 1) / V ≤ C0 := by rw [hV]; exact k0
  have hA : (2 * P + 1) * q ≤ C1 * (q * U) := by
    have : 2 * P + 1 ≤ C1 * U := by rw [hU]; nlinarith
    nlinarith
  have hg0 : 0 ≤ q * U := mul_nonneg hq0 hUpos.le
  have hB0 : 0 ≤ B := le_trans (mul_nonneg hg0 (by linarith)) hqU
  have hgB : q * U ≤ B := by nlinarith
  have hD : (P + 1) * m ≤ C0 * (B - q * U) + (P + 1) := by
    have e : (P + 1) * m = ((P + 1) / V) * (m * V) := by field_simp
    rw [e]
    have h1 : ((P + 1) / V) * (m * V) ≤ ((P + 1) / V) * (B - q * U + V) :=
      mul_le_mul (le_refl _) hmV (mul_nonneg hm0 hVpos.le) (by positivity)
    have h2 : ((P + 1) / V) * (B - q * U + V) = ((P + 1) / V) * (B - q * U) + (P + 1) := by
      field_simp
    have h3 : ((P + 1) / V) * (B - q * U) ≤ C0 * (B - q * U) :=
      mul_le_mul_of_nonneg_right k0' (by linarith)
    linarith
  have hE : (q * U) * (2 * w) ≤ 2 * B := by
    have : (q * U) * w ≤ B := by
      calc (q * U) * w ≤ (q * U) * Wd := mul_le_mul_of_nonneg_left hWd hg0
        _ ≤ B := hqU
    nlinarith
  have hF : C1 * (q * U) + C0 * (B - q * U) + (P + 1) ≤ (B / n) * (1 + c / n) + (P + 1) := by
    have e : C1 * (q * U) + C0 * (B - q * U) = (B / n) * (1 + (x0 + 0.51) / n) +
        (q * U) * (2 * w) / n ^ 2 := by
      simp only [hC0, hC1]; field_simp; ring
    have h4 : (q * U) * (2 * w) / n ^ 2 ≤ 2 * B / n ^ 2 :=
      div_le_div_of_nonneg_right hE (by positivity)
    have e2 : (B / n) * (1 + (x0 + 0.51) / n) + 2 * B / n ^ 2 =
        (B / n) * (1 + (x0 + 2.51) / n) := by field_simp; ring
    have h5 : (B / n) * (1 + (x0 + 2.51) / n) ≤ (B / n) * (1 + c / n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (x0 + 2.51) / n ≤ c / n := div_le_div_of_nonneg_right hc hn0.le
      linarith
    linarith
  linarith

end DenseMcsp
