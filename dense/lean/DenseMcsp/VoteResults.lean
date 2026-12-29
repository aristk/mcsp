/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CommonLawProof
import DenseMcsp.MainWide
import DenseMcsp.Vote

/-!
# Integer votes at the dense threshold (Corollary 7 in §2.2)

The wide lookup gives the finite bound at the size in Theorem 1.
For a fixed gap from three, the ordinary lookup gives an exponent proportional
to the truth-table length divided by its logarithm.
-/

namespace DenseMcsp.Vote

open Finset Research.B2 DenseMcsp

/-- At the size in Theorem 1, every exact integer vote has mass above 2^(D/(2^40 n^24)). -/
theorem vote_three_wide {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 2 ^ 128 ≤ n) (order : Fin (2 ^ n) ≃ Bits n)
    (a : ι → ℤ) (t : ℤ) (c : ι → Circuit (2 ^ n))
    (hc : ∀ j, ((c j).cost : ℝ) ≤ (3 - 11 * (wOf n : ℝ) / n) * 2 ^ n)
    (hex : ∀ x : Table n, MCSP x (2 ^ n / n) ↔
      t ≤ tally a (fun j => (c j).eval (fun k => x (order k)))) :
    (2 : ℝ) ^ ((2 : ℝ) ^ n / (2 ^ 40 * (n : ℝ) ^ 24)) < massOf a := by
  have hb := wide_slack hn
  have hb0 : 0 ≤ wideBudget n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl := (w_facts hn).2.2.2
    have h11 : 11 * (wOf n : ℝ) < n := by exact_mod_cast (show 11 * wOf n < n by omega)
    have hpos : 0 ≤ 3 - 11 * (wOf n : ℝ) / n := by linarith [(div_lt_one hn0).mpr h11]
    linarith [mul_nonneg hpos (by positivity : 0 ≤ (2 : ℝ) ^ n)]
  refine mass_of_exponent (by positivity) (scaled_exponent hn) ?_
  by_contra! h
  obtain ⟨yes, no⟩ := sampler_of_small order a t c h hex
  obtain ⟨i, _, _, hi⟩ := wide_threshold exactTree wideLaw hn order
    univ (prob a t) (fun j _ => prob_nonneg a t j) (prob_sum a t) (draw a c) yes no
  exact hi.not_ge (draw_cost a c hb0 (fun j => (add_le_add_left (hc j) 1).trans hb) i)

/-- Choose u once, then take n ≥ 2^u. Each term in the loss costs at most ε/2,
including an extra 1/n for the complement. -/
lemma fixed_slack {ε : ℝ} (hε : 0 < ε) {n u : ℕ} (hn : 2 ^ 128 ≤ n)
    (hu : 128 ≤ u) (huw : u ≤ wOf n) (huε : 146 ≤ ε * u) :
    0 < rho n u 1 ∧
    (3 - ε) * 2 ^ n + 1 ≤
      (9 * (1 : ℝ) - 6 - (27 * (wOf n : ℝ) + 45) / n - 73 / 2 ^ u) * 2 ^ n := by
  obtain ⟨hw, _, _, hl⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw' : (128 : ℝ) ≤ wOf n := by exact_mod_cast hw
  have hu' : (128 : ℝ) ≤ u := by exact_mod_cast hu
  have h2u : (u : ℝ) < 2 ^ u := by exact_mod_cast (Nat.lt_two_pow_self (n := u))
  constructor
  · have hs : (3 * (wOf n : ℝ) + 5) / n < 1 / 2 := by
      rw [div_lt_div_iff₀ hn0 (by norm_num)]
      exact_mod_cast (show (3 * wOf n + 5) * 2 < 1 * n by omega)
    have ht : (1 : ℝ) / 2 ^ u < 1 / 16 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    rw [rho, theta]
    linarith
  · have he : 146 ≤ ε * wOf n :=
      huε.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast huw) hε.le)
    have hsq : (wOf n : ℝ) ^ 2 ≤ n := by
      have := w_sq_le hw
      have := pow_pred_w_lt hn
      exact_mod_cast (show (wOf n) ^ 2 ≤ n by omega)
    have h1 : (27 * (wOf n : ℝ) + 46) / n ≤ ε / 2 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (wOf n : ℝ)),
        mul_le_mul_of_nonneg_left hsq hε.le]
    have h2 : (73 : ℝ) / 2 ^ u ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left h2u.le hε.le]
    have hD : (1 : ℝ) ≤ 1 / n * 2 ^ n := by
      rw [one_div_mul_eq_div, le_div_iff₀ hn0, one_mul]
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have e : (27 * (wOf n : ℝ) + 46) / n = (27 * wOf n + 45) / n + 1 / n := by ring
    calc
      _ ≤ (3 - ε + 1 / n) * 2 ^ n := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- For each fixed gap ε from three there is a uniform positive constant k such that
the total absolute weight exceeds 2^(k D/n), for all sufficiently large n. -/
theorem vote_fixed {ε : ℝ} (hε : 0 < ε) (h3 : ε ≤ 3) :
    ∃ k : ℝ, 0 < k ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ {ι : Type*} [Fintype ι] (order : Fin (2 ^ n) ≃ Bits n)
        (a : ι → ℤ) (t : ℤ) (c : ι → Circuit (2 ^ n)),
        (∀ j, ((c j).cost : ℝ) ≤ (3 - ε) * 2 ^ n) →
        (∀ x : Table n, MCSP x (2 ^ n / n) ↔
          t ≤ tally a (fun j => (c j).eval (fun l => x (order l)))) →
        (2 : ℝ) ^ (k * 2 ^ n / n) < massOf a := by
  obtain ⟨u, hu⟩ := exists_nat_gt (max (128 : ℝ) (146 / ε))
  have hu128 : 128 ≤ u := by exact_mod_cast (le_max_left _ _).trans hu.le
  have huε : 146 ≤ ε * u := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp ((le_max_right _ _).trans hu.le)
  refine ⟨1 / (2 * 2 ^ (23 * u + 16)), by positivity, 2 ^ u, ?_⟩
  intro n hn ι inst order a t c hc hex
  have hn' : 2 ^ 128 ≤ n := (Nat.pow_le_pow_right (by norm_num) hu128).trans hn
  have huw : u ≤ wOf n := (Nat.pow_le_pow_iff_right (by norm_num : 1 < (2 : ℕ))).mp
    (hn.trans (w_facts hn').2.1)
  obtain ⟨hρ, hb⟩ := fixed_slack hε hn' hu128 huw huε
  have hpos : 0 ≤ (3 - ε) * 2 ^ n := mul_nonneg (sub_nonneg.mpr h3) (by positivity)
  have hs : sOf n 1 = 2 ^ n / n := by
    simpa [sOf] using (Nat.floor_div_eq_div (K := ℝ) (2 ^ n) n)
  have hm := vote exactTree commonLaw hn' (by omega) huw one_pos le_rfl hρ order a t c
    ((add_nonneg hpos one_pos.le).trans hb) (fun j => (add_le_add_left (hc j) 1).trans hb)
    (by simpa only [hs] using hex)
  refine mass_of_exponent (by positivity) ?_ hm
  have he : (1 : ℝ) / (2 * 2 ^ (23 * u + 16)) * 2 ^ n / n =
      2 ^ n / (2 ^ (23 * u + 16) * n) / 2 := by ring
  rw [he]
  linarith [exponent_ge_four hn' huw]

end DenseMcsp.Vote
