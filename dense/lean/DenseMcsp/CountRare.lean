/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CircuitDesc
import Mathlib.Data.Nat.Choose.Central
import DenseMcsp.Statements

set_option linter.unusedSectionVars false

/-!
# Counting the tables of small circuits

The natural-number estimates for the count of §5.1 of `dense-mcsp.tex`.
-/

namespace DenseMcsp

open Finset

theorem catalan_le_four_pow' (k : ℕ) : catalan k ≤ 4 ^ k := by
  rw [catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k)

/-- One term of the count: `descCount n k ≤ 64^{s₀} (2 s₀)^{s₀+1}` for `k ≤ s₀` and `n+2 ≤ s₀`. -/
theorem descCount_le_pow (n k s0 : ℕ) (hk : k ≤ s0) (hn : n + 2 ≤ s0) :
    descCount n k ≤ 64 ^ s0 * (2 * s0) ^ (s0 + 1) := by
  refine (descCount_le k n).trans ?_
  have h1 : (n + k + 2) ≤ 2 * s0 := by omega
  calc catalan k * 16 ^ k * (n + k + 2) ^ (k + 1)
      ≤ 4 ^ k * 16 ^ k * (2 * s0) ^ (k + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (catalan_le_four_pow' k))
          (Nat.pow_le_pow_left h1 _)
    _ = 64 ^ k * (2 * s0) ^ (k + 1) := by
        rw [← mul_pow]; norm_num
    _ ≤ 64 ^ s0 * (2 * s0) ^ (s0 + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk)
          (Nat.pow_le_pow_right (by omega) (by omega))

/-- The sum over all sizes up to `s ≤ s₀`. -/
theorem descCount_sum_le (n s s0 : ℕ) (hs : s ≤ s0) (hn : n + 2 ≤ s0) :
    ∑ k ∈ range (s + 1), descCount n k ≤ (s0 + 1) * (64 ^ s0 * (2 * s0) ^ (s0 + 1)) := by
  calc ∑ k ∈ range (s + 1), descCount n k
      ≤ ∑ _k ∈ range (s + 1), 64 ^ s0 * (2 * s0) ^ (s0 + 1) :=
        sum_le_sum fun k hk => descCount_le_pow n k s0 (by simp at hk; omega) hn
    _ = (s + 1) * (64 ^ s0 * (2 * s0) ^ (s0 + 1)) := by simp
    _ ≤ (s0 + 1) * (64 ^ s0 * (2 * s0) ^ (s0 + 1)) := Nat.mul_le_mul_right _ (by omega)

open Research.B2 Classical in
/-- The tables of circuits of cost at most `s` are covered by descriptions. -/
theorem card_mcsp_le (n s : ℕ) :
    (Finset.univ.filter fun x : Table n => MCSP x s).card ≤
      ∑ k ∈ range (s + 1), descCount n k := by
  obtain ⟨D, hD, hcov⟩ := circuit_cover n s
  let F : Desc → Table n := fun d ρ => (evalD (List.ofFn ρ) d).1
  have hsub : (Finset.univ.filter fun x : Table n => MCSP x s) ⊆ D.image F := by
    intro x hx
    obtain ⟨c, hc1, hc2⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨d, hdD, hd⟩ := hcov c hc2
    exact Finset.mem_image.mpr ⟨d, hdD, by funext ρ; rw [← hc1, hd ρ]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hD)

theorem pow_mul_le_aux (m : ℕ) (hm : 7 ≤ m) : 2 * m * (m + 1) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

theorem sq_le_two_pow_aux (n : ℕ) (hn : 8 ≤ n) : n * (n + 2) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

/-- Sum bound times `n^s₀`, in the form needed for the real estimate. -/
theorem count_mul_le (n s0 : ℕ) (hs0 : 7 ≤ s0) (hn : s0 * n ≤ 2 ^ n) :
    (s0 + 1) * (64 ^ s0 * (2 * s0) ^ (s0 + 1)) * n ^ s0 ≤ 2 ^ ((n + 8) * s0) := by
  have e : (s0 + 1) * (64 ^ s0 * (2 * s0) ^ (s0 + 1)) * n ^ s0 =
      (2 * s0 * (s0 + 1)) * (128 * (s0 * n)) ^ s0 := by
    rw [mul_pow, mul_pow, pow_succ, mul_pow]
    have : (128 : ℕ) ^ s0 = 64 ^ s0 * 2 ^ s0 := by rw [← mul_pow]; norm_num
    rw [this]; ring
  rw [e]
  calc (2 * s0 * (s0 + 1)) * (128 * (s0 * n)) ^ s0
      ≤ 2 ^ s0 * (128 * 2 ^ n) ^ s0 :=
        Nat.mul_le_mul (pow_mul_le_aux s0 hs0) (Nat.pow_le_pow_left (by omega) _)
    _ = 2 ^ ((n + 8) * s0) := by
        rw [← mul_pow, show 2 * (128 * 2 ^ n) = 2 ^ (n + 8) by ring, ← pow_mul]

open Research.B2 Classical in
theorem U_mcsp_eq (n s : ℕ) :
    U (fun x : Table n => MCSP x s) =
      ((Finset.univ.filter fun x : Table n => MCSP x s).card : ℝ) / 2 ^ (2 ^ n) := by
  have hc : Fintype.card (Table n) = 2 ^ (2 ^ n) := by
    simp [Fintype.card_bool]
  have hs : ∑ x : Table n, ind (MCSP x s) =
      ((Finset.univ.filter fun x : Table n => MCSP x s).card : ℝ) := by
    simp [ind, Finset.sum_boole]
  unfold U
  rw [hs]
  have : (Fintype.card (Table n) : ℝ) = 2 ^ (2 ^ n) := by exact_mod_cast hc
  rw [this]

/-- The real-number core: from `count · n^s₀ ≤ 2^{(n+8) s₀}` and `s₀ n ≤ 2^n` to the rarity. -/
theorem rare_real (n s0 c : ℕ) (hn : 2 ^ 128 ≤ n) (hs : s0 * n ≤ 2 ^ n)
    (hc : (c : ℝ) * (n : ℝ) ^ s0 ≤ 2 ^ ((n + 8) * s0)) :
    (c : ℝ) / 2 ^ (2 ^ n) ≤ (2 : ℝ) ^ (-(120 * ((2 : ℝ) ^ n / n))) := by
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hn128 : (2 : ℝ) ^ 128 ≤ n := by exact_mod_cast hn
  set T : ℝ := (2 : ℝ) ^ n / n with hT
  have hT0 : 0 ≤ T := by positivity
  have hsT : (s0 : ℝ) ≤ T := by
    rw [hT, le_div_iff₀ hn0]; exact_mod_cast hs
  -- c ≤ B ^ s0 with B = 2^(n+8)/n
  set B : ℝ := (2 : ℝ) ^ (n + 8) / n with hB
  have hB1 : 1 ≤ B := by
    rw [hB, le_div_iff₀ hn0, one_mul]
    have : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    calc (n : ℝ) ≤ 2 ^ n := this
      _ ≤ 2 ^ (n + 8) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hcB : (c : ℝ) ≤ B ^ s0 := by
    rw [hB, div_pow, le_div_iff₀ (by positivity), ← pow_mul]
    exact hc
  have hBT : B ^ s0 ≤ B ^ T := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hB1 hsT
  -- B ^ T = 2^(2^n) * (256/n)^T
  have h2T : ((2 : ℝ) ^ n) ^ T = 2 ^ (2 ^ n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [← Real.rpow_natCast (2 : ℝ) (2 ^ n)]
    congr 1
    rw [hT]; push_cast; field_simp
  have hBsplit : B = (2 : ℝ) ^ n * (256 / n) := by
    rw [hB, pow_add]; field_simp; norm_num
  have hBT2 : B ^ T = 2 ^ (2 ^ n) * (256 / (n : ℝ)) ^ T := by
    rw [hBsplit, Real.mul_rpow (by positivity) (by positivity), h2T]
  have h256 : 256 / (n : ℝ) ≤ (2 : ℝ) ^ (-120 : ℝ) := by
    have e1 : (2 : ℝ) ^ (-120 : ℝ) = ((2 : ℝ) ^ 120)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), show (120 : ℝ) = ((120 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have e2 : (256 : ℝ) / 2 ^ 128 = ((2 : ℝ) ^ 120)⁻¹ := by norm_num
    calc 256 / (n : ℝ) ≤ 256 / 2 ^ 128 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hn128
      _ = (2 : ℝ) ^ (-120 : ℝ) := by rw [e1, e2]
  have hfin : (256 / (n : ℝ)) ^ T ≤ (2 : ℝ) ^ (-(120 * T)) := by
    calc (256 / (n : ℝ)) ^ T ≤ ((2 : ℝ) ^ (-120 : ℝ)) ^ T :=
          Real.rpow_le_rpow (by positivity) h256 hT0
      _ = (2 : ℝ) ^ (-(120 * T)) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hpos : (0 : ℝ) < 2 ^ (2 ^ n) := by positivity
  rw [div_le_iff₀ hpos]
  calc (c : ℝ) ≤ B ^ T := hcB.trans hBT
    _ = 2 ^ (2 ^ n) * (256 / (n : ℝ)) ^ T := hBT2
    _ ≤ 2 ^ (2 ^ n) * (2 : ℝ) ^ (-(120 * T)) := mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = (2 : ℝ) ^ (-(120 * T)) * 2 ^ (2 ^ n) := by ring

theorem two_rpow_sq (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (x * 2) := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ x) 2, ← Real.rpow_mul (by norm_num)]
  norm_num

open Research.B2 Classical in
/-- First half of Theorem 3: the tables of small circuits are rare, `U(Y) ≤ α²`. -/
theorem rare_bound (n u : ℕ) (σ : ℝ) (hn : 2 ^ 128 ≤ n) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) :
    U (fun x : Table n => MCSP x (sOf n σ)) ≤ alpha n u ^ 2 := by
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℕ) < n := lt_of_lt_of_le (by positivity) hn
    exact_mod_cast this
  have hn8 : 8 ≤ n := le_trans (by norm_num) hn
  set s := sOf n σ with hs_def
  set s0 := max s (n + 2) with hs0_def
  have hsn : s * n ≤ 2 ^ n := by
    have h1 : (s : ℝ) ≤ σ * 2 ^ n / n := Nat.floor_le (by positivity)
    have h2 : (s : ℝ) * n ≤ 2 ^ n := by
      rw [le_div_iff₀ hn0] at h1
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
    exact_mod_cast h2
  have hs0n : s0 * n ≤ 2 ^ n := by
    rcases le_total s (n + 2) with h | h
    · rw [hs0_def, max_eq_right h]
      have := sq_le_two_pow_aux n hn8
      nlinarith
    · rw [hs0_def, max_eq_left h]; exact hsn
  have h7 : 7 ≤ s0 := le_trans (by omega) (le_max_right s (n + 2))
  have hsum := descCount_sum_le n s s0 (le_max_left _ _) (le_max_right _ _)
  have hcard := (card_mcsp_le n s).trans hsum
  have hc : ((Finset.univ.filter fun x : Table n => MCSP x s).card : ℝ) * (n : ℝ) ^ s0 ≤
      2 ^ ((n + 8) * s0) := by
    have := (Nat.mul_le_mul_right (n ^ s0) hcard).trans (count_mul_le n s0 h7 hs0n)
    exact_mod_cast this
  rw [U_mcsp_eq]
  refine (rare_real n s0 _ hn hs0n hc).trans ?_
  unfold alpha
  rw [two_rpow_sq]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hp : (1 : ℝ) ≤ 2 ^ (23 * u + 16) := one_le_pow₀ (by norm_num)
  have hT0 : (0 : ℝ) ≤ 2 ^ n / n := by positivity
  have : (2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n) ≤ 2 ^ n / n := by
    apply div_le_div_of_nonneg_left (by positivity) hn0
    nlinarith
  nlinarith

end DenseMcsp
