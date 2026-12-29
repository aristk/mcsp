/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.Order.Floor.Semifield
import DenseMcsp.Transfer

/-!
# Corollary 6 and Theorem 1 of `dense-mcsp.tex`, assuming Theorems 2 and 3

`variable_threshold` is Corollary 6. `main_dense` gives the second bound of Theorem 1.
`main_three` gives the loss `28w/n` at the first threshold. `ThresholdWide` sharpens it to
`11w/n` as in Theorem 1. The suffix `_third` denotes the error-`1/3` case.
A randomized circuit is a finite family `coins` of deterministic circuits `c i` with
weights `q i`. "`g_max > B`" is stated as: some draw of positive weight has more than `B`
gates.
-/

namespace DenseMcsp

open Finset Research.B2

/-- Facts about `w = ⌈log₂ n⌉` for `n ≥ 2^128`. -/
theorem w_facts {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    128 ≤ wOf n ∧ n ≤ 2 ^ wOf n ∧ 2 ^ wOf n < 2 * n ∧ wOf n * 2 ^ 110 < n := by
  have h1 : n ≤ 2 ^ wOf n := Nat.le_pow_clog (by norm_num) n
  have hw : 128 ≤ wOf n := by
    by_contra hlt
    push Not at hlt
    have h127 : 2 ^ wOf n ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : (2 : ℕ) ^ 127 < 2 ^ 128 := by norm_num
    linarith
  have h2 : 2 ^ (wOf n).pred < n := Nat.pow_pred_clog_lt_self 2 (by linarith)
  obtain ⟨k, hk⟩ : ∃ k, wOf n = k + 1 := ⟨wOf n - 1, by omega⟩
  have h2' : 2 ^ k < n := by simpa [hk] using h2
  have grow : ∀ m, 127 ≤ m → (m + 1) * 2 ^ 110 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [pow_succ 2 m]
      have := Nat.mul_le_mul_right (2 ^ 110) (show m + 1 + 1 ≤ 2 * (m + 1) by omega)
      rw [mul_assoc] at this
      linarith
  have h3 := grow k (by omega)
  refine ⟨hw, h1, ?_, ?_⟩
  · rw [hk, pow_succ]; linarith
  · rw [hk]; linarith

/-- A positive total weight of draws with property `P` gives one such draw. -/
theorem exists_of_sum_pos {C : Type*} {coins : Finset C} {q : C → ℝ} {P : C → Prop}
    [DecidablePred P] (h : 0 < ∑ i ∈ coins, if P i then q i else 0) :
    ∃ i ∈ coins, 0 < q i ∧ P i := by
  by_contra hne
  push Not at hne
  have : ∑ i ∈ coins, (if P i then q i else 0) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    split_ifs with hp
    · exact not_lt.1 fun hq => hne i hi hq hp
    · exact le_refl 0
  linarith

theorem alpha_pos (n u : ℕ) : 0 < alpha n u := Real.rpow_pos_of_pos (by norm_num) _

theorem alpha_sq (n u : ℕ) :
    alpha n u ^ 2 =
      Real.exp (-(2 * Real.log 2 * ((2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n)))) := by
  unfold alpha
  rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem two_rpow_neg_three : (2 : ℝ) ^ (-3 : ℝ) = 1 / 8 := by
  rw [Real.rpow_neg (by norm_num), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

theorem two_rpow_neg_four : (2 : ℝ) ^ (-4 : ℝ) = 1 / 16 := by
  rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  norm_num

/-- Corollary 6 of `dense-mcsp.tex` (variable threshold). -/
theorem variable_threshold (tree : ExactTree) (law : CommonLaw) {n u : ℕ} {σ : ℝ}
    (hn : 2 ^ 128 ≤ n) (hu : 40 ≤ u) (huw : u ≤ wOf n) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hρ : 0 < rho n u σ) (order : Fin (2 ^ n) ≃ Bits n)
    {C : Type*} (coins : Finset C) (q : C → ℝ) (hq : ∀ i ∈ coins, 0 ≤ q i)
    (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (sOf n σ) →
      1 / 2 + alpha n u / 2 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (sOf n σ) →
      1 / 2 + alpha n u / 2 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧
      (9 * σ - 6 - (27 * wOf n + 45) / n - 73 / 2 ^ u) * 2 ^ n < (c i).cost := by
  obtain ⟨hw128, hnw, -, hw110⟩ := w_facts hn
  have hw5 : 24 * wOf n + 18 ≤ n := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDpos : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = (9 * σ - 6 - (27 * wOf n + 45) / n - 73 / 2 ^ u) * 2 ^ n :=
    ⟨_, rfl⟩
  rw [← hbdef]
  rcases lt_or_ge b 0 with hb0 | hb0
  · obtain ⟨i, hi, hqi, -⟩ := exists_of_sum_pos (coins := coins) (q := q) (P := fun _ => True)
      (by simp [hsum])
    exact ⟨i, hi, hqi, by have := (Nat.cast_nonneg (c i).cost : (0 : ℝ) ≤ _); linarith⟩
  obtain ⟨hY, ν, hν0, hν1, hνY, hlaw⟩ := law n u σ hn hu huw hσ0 hσ1 hρ
  have hρe : rho n u σ = σ - (3 * wOf n + 5) / n - 8 * (1 / 2 ^ u) := rfl
  have hb : b = 9 * (rho n u σ * 2 ^ n) - 6 * 2 ^ n - 1 / 2 ^ u * 2 ^ n := by
    rw [hbdef, hρe]; ring
  -- `θD = 2^(n-u)` is at least `32`.
  have hθD : 32 ≤ 1 / 2 ^ u * (2 : ℝ) ^ n := by
    have h1 : (2 : ℝ) ^ (u + 5) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (32 : ℝ) * 2 ^ u = 2 ^ (u + 5) := by rw [pow_add]; ring
      _ ≤ 2 ^ n := h1
  have hθ0 : 0 ≤ (1 : ℝ) / 2 ^ u := by positivity
  have hρ1 : rho n u σ ≤ 1 := by
    have : 0 ≤ (3 * (wOf n : ℝ) + 5) / n := by positivity
    rw [hρe]; linarith
  have hρD1 : rho n u σ * 2 ^ n ≤ 2 ^ n := by nlinarith
  have hρ23 : 2 / 3 * 2 ^ n ≤ rho n u σ * 2 ^ n := by linarith
  -- The depth threshold `h = ⌊ρD⌋`.
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ, h = ⌊rho n u σ * 2 ^ n⌋₊ := ⟨_, rfl⟩
  have hρD0 : 0 ≤ rho n u σ * 2 ^ n := mul_nonneg hρ.le hDpos.le
  have hh_le : (h : ℝ) ≤ rho n u σ * 2 ^ n := by rw [hhdef]; exact Nat.floor_le hρD0
  have hh_gt : rho n u σ * 2 ^ n < h + 1 := by rw [hhdef]; exact Nat.lt_floor_add_one _
  have hD2 : (2 : ℝ) ≤ 2 ^ n := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ n by omega)
    simpa using this
  have hh1 : 1 ≤ h := by
    rw [hhdef]; apply Nat.le_floor; push_cast; linarith
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hDcast : ((2 ^ n : ℕ) : ℝ) = 2 ^ n := by push_cast; ring
  -- The gap `9h - 6D - b` is at least `θD/2`.
  have hgap : 1 / 2 ^ u * 2 ^ n / 2 ≤ 9 * h - 6 * 2 ^ n - b := by linarith
  have hgap0 : 0 < 1 / 2 ^ u * (2 : ℝ) ^ n / 2 := by linarith
  -- `α ≤ 1/16`.
  have hy4 : (4 : ℝ) ≤ (2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : 4 * 2 ^ (23 * u + 16) * n ≤ 2 ^ n :=
      calc 4 * 2 ^ (23 * u + 16) * n ≤ 4 * 2 ^ (23 * u + 16) * 2 ^ wOf n :=
            Nat.mul_le_mul_left _ hnw
        _ = 2 ^ (23 * u + 18 + wOf n) := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((4 * 2 ^ (23 * u + 16) * n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    linarith
  have hα16 : alpha n u ≤ 1 / 16 := by
    rw [← two_rpow_neg_four]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- `η_b < α²`.
  have hη : Real.exp (-((9 * h - 6 * 2 ^ n - b) ^ 2 / (18 * h))) < alpha n u ^ 2 := by
    rw [alpha_sq]
    apply Real.exp_lt_exp.2
    apply neg_lt_neg
    -- `(θD/2)²/(18D) ≤ gap²/(18h)`
    have step1 : (1 / 2 ^ u * 2 ^ n / 2) ^ 2 / (18 * 2 ^ n) ≤
        (9 * h - 6 * 2 ^ n - b) ^ 2 / (18 * h) := by
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hgap0.le hgap 2) (by positivity)
      linarith
    -- `2 log 2 · D/(Kn) < (θD/2)²/(18D)`
    have hK : (2 : ℝ) ^ (23 * u + 16) = (2 ^ u) ^ 2 * 2 ^ (21 * u + 16) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    have hA : (0 : ℝ) < 2 ^ u := by positivity
    have hKr : (65536 : ℝ) ≤ 2 ^ (21 * u + 16) := by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 16 ≤ 21 * u + 16 by omega)
      norm_num at this ⊢
      linarith
    have hlog : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have e1 : 2 * Real.log 2 * ((2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n)) =
        (2 * Real.log 2 / (2 ^ (21 * u + 16) * n)) * (2 ^ n / (2 ^ u) ^ 2) := by
      rw [hK]; field_simp
    have e2 : (1 / 2 ^ u * (2 : ℝ) ^ n / 2) ^ 2 / (18 * 2 ^ n) = (1 / 72) * (2 ^ n / (2 ^ u) ^ 2) := by
      field_simp; ring
    have hsmall : 2 * Real.log 2 / (2 ^ (21 * u + 16) * n) < 1 / 72 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (65536 : ℝ) ≤ 2 ^ (21 * u + 16) * n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        nlinarith
      nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have step2 : 2 * Real.log 2 * ((2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n)) <
        (1 / 2 ^ u * 2 ^ n / 2) ^ 2 / (18 * 2 ^ n) := by
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right hsmall (by positivity)
    linarith
  -- The law on systems of at most `h` equations.
  have law' : ∀ E : System (Bits n), E.length ≤ h →
      (1 - alpha n u) * U (InCell E) ≤ mass ν (InCell E) := by
    intro E hE
    apply hlaw E
    have : (E.length : ℝ) ≤ h := by exact_mod_cast hE
    linarith
  have key := transfer tree (D := 2 ^ n) Nat.one_le_two_pow order
    (fun x : Table n => MCSP x (sOf n σ)) ν (α := alpha n u) (δ := alpha n u / 2) (b := b)
    hh1 (alpha_pos n u) hα16 hY hν0 hν1 hνY law' coins q hq hsum c yes no
    (by rw [hDcast]; linarith) (by rw [hDcast]; exact hη)
  have pos : 0 < ∑ i ∈ coins, if b < (c i).cost then q i else 0 := by linarith
  exact exists_of_sum_pos pos

/-- `(27w + 45)/n ≤ 2^(-100)` for `n ≥ 2^128`. -/
theorem w_small {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    (27 * (wOf n : ℝ) + 45) / n ≤ 1 / 2 ^ 100 := by
  obtain ⟨hw128, -, -, hw110⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnat : (27 * wOf n + 45) * 2 ^ 100 ≤ n :=
    calc (27 * wOf n + 45) * 2 ^ 100 ≤ (1024 * wOf n) * 2 ^ 100 :=
          Nat.mul_le_mul_right _ (by omega)
      _ = wOf n * 2 ^ 110 := by ring
      _ ≤ n := hw110.le
  rw [div_le_div_iff₀ hn0 (by positivity)]
  have : (((27 * wOf n + 45) * 2 ^ 100 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
  push_cast at this
  linarith

/-- The common distribution alone gives `g_max > (3 - 28w/n)D` for `MCSP_{⌊D/n⌋}`
    at success probability `1/2 + 2^(-D/n^25 - 1)` on every input. -/
theorem main_three (tree : ExactTree) (law : CommonLaw) {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (3 - 28 * (wOf n : ℝ) / n) * 2 ^ n < (c i).cost := by
  obtain ⟨hw128, hnw, hwn, hw110⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2w : (n : ℝ) ≤ 2 ^ wOf n := by exact_mod_cast hnw
  have hs : sOf n 1 = 2 ^ n / n := by
    unfold sOf
    rw [one_mul, show ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_div_eq_div (2 ^ n) n
  have hθw : (1 : ℝ) / 2 ^ wOf n ≤ 1 / n := one_div_le_one_div_of_le hn0 h2w
  have hρ : 0 < rho n (wOf n) 1 := by
    have hsmall : (3 * (wOf n : ℝ) + 13) < n := by
      have : 3 * wOf n + 13 < n := by linarith
      exact_mod_cast this
    have e : (3 * (wOf n : ℝ) + 13) / n = (3 * wOf n + 5) / n + 8 * (1 / n) := by
      field_simp; ring
    have : (3 * (wOf n : ℝ) + 13) / n < 1 := by rw [div_lt_one hn0]; exact hsmall
    have hρe : rho n (wOf n) 1 = 1 - (3 * wOf n + 5) / n - 8 * (1 / 2 ^ wOf n) := rfl
    rw [hρe]
    linarith
  have hKn : 2 ^ (23 * wOf n + 16) * n ≤ n ^ 25 := by
    have h1 : (2 ^ wOf n) ^ 23 ≤ (2 * n) ^ 23 := Nat.pow_le_pow_left hwn.le 23
    have h2 : 2 ^ 39 ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hn
    calc 2 ^ (23 * wOf n + 16) * n = (2 ^ wOf n) ^ 23 * 2 ^ 16 * n := by ring
      _ ≤ (2 * n) ^ 23 * 2 ^ 16 * n := by gcongr
      _ = 2 ^ 39 * n ^ 24 := by ring
      _ ≤ n * n ^ 24 := by gcongr
      _ = n ^ 25 := by ring
  have hadv : alpha n (wOf n) / 2 ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold alpha
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast hKn
  obtain ⟨i, hi, hqi, hc⟩ := variable_threshold tree law hn (by omega) le_rfl one_pos le_rfl hρ
    order coins q hq hsum c
    (fun x hx => le_trans (by linarith) (yes x (by rwa [hs] at hx)))
    (fun x hx => le_trans (by linarith) (no x (by rwa [hs] at hx)))
  refine ⟨i, hi, hqi, lt_of_le_of_lt ?_ hc⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h73 : (73 : ℝ) / 2 ^ wOf n ≤ 73 / n := div_le_div_of_nonneg_left (by norm_num) hn0 h2w
  have h118 : (118 : ℝ) ≤ wOf n := by exact_mod_cast (show 118 ≤ wOf n by omega)
  have : (27 * (wOf n : ℝ) + 45) / n + 73 / n ≤ 28 * wOf n / n := by
    rw [← add_div, div_le_div_iff_of_pos_right hn0]
    linarith
  linarith

/-- Theorem 1 of `dense-mcsp.tex`, second statement: `g_max > 2.994149999 D` for
    `MCSP_{⌊0.99935 D/n⌋}` at success probability `1/2 + 2^(-D/(2^1000 n) - 1)`. The size
    bound `19987·2^n/(20000 n)` is Kavanagh's `DenseSampler.cap n`. -/
theorem main_dense (tree : ExactTree) (law : CommonLaw) {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (19987 * 2 ^ n / (20000 * n)) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (2 ^ 1000 * n)) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (19987 * 2 ^ n / (20000 * n)) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (2 ^ 1000 * n)) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (2994149999 / 1000000000 : ℝ) * 2 ^ n < (c i).cost := by
  obtain ⟨hw128, -, -, -⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall := w_small hn
  have hs : sOf n (19987 / 20000) = 19987 * 2 ^ n / (20000 * n) := by
    unfold sOf
    rw [show (19987 / 20000 : ℝ) * 2 ^ n / n =
        ((19987 * 2 ^ n : ℕ) : ℝ) / ((20000 * n : ℕ) : ℝ) by push_cast; field_simp]
    exact Nat.floor_div_eq_div _ _
  have hρ : 0 < rho n 40 (19987 / 20000) := by
    have hρe : rho n 40 (19987 / 20000) =
        19987 / 20000 - (3 * wOf n + 5) / n - 8 * (1 / 2 ^ 40) := rfl
    have : (3 * (wOf n : ℝ) + 5) / n ≤ (27 * wOf n + 45) / n :=
      div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg (wOf n) : (0 : ℝ) ≤ _)]) hn0.le
    rw [hρe]
    have : (1 : ℝ) / 2 ^ 100 < 1 / 2 := by norm_num
    norm_num at *
    linarith
  have hadv : alpha n 40 / 2 ≤ (2 : ℝ) ^ (-((2 : ℝ) ^ n / (2 ^ 1000 * n)) - 1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold alpha
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply neg_le_neg
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) hn0.le
  obtain ⟨i, hi, hqi, hc⟩ := variable_threshold tree law hn le_rfl (by omega) (by norm_num)
    (by norm_num) hρ order coins q hq hsum c
    (fun x hx => le_trans (by linarith) (yes x (by rwa [hs] at hx)))
    (fun x hx => le_trans (by linarith) (no x (by rwa [hs] at hx)))
  refine ⟨i, hi, hqi, lt_of_le_of_lt ?_ hc⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : (1 : ℝ) / 2 ^ 100 + 73 / 2 ^ 40 ≤ 9 * (19987 / 20000) - 6 - 2994149999 / 1000000000 := by
    norm_num
  linarith

/-- `1/2 + 2^(-y-1) ≤ 2/3` once `y ≥ 2`. -/
theorem third_le {y : ℝ} (hy : 2 ≤ y) : 1 / 2 + (2 : ℝ) ^ (-y - 1) ≤ 2 / 3 := by
  have : (2 : ℝ) ^ (-y - 1) ≤ 2 ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [two_rpow_neg_three] at this
  linarith

/-- The bound with loss `28w/n` at error `1/3`. -/
theorem main_three_third (tree : ExactTree) (law : CommonLaw) {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (3 - 28 * (wOf n : ℝ) / n) * 2 ^ n < (c i).cost := by
  obtain ⟨hw128, hnw, -, hw110⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy : (2 : ℝ) ≤ 2 ^ n / (n : ℝ) ^ 25 := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : 2 * n ^ 25 ≤ 2 ^ n :=
      calc 2 * n ^ 25 ≤ 2 * (2 ^ wOf n) ^ 25 := by gcongr
        _ = 2 ^ (25 * wOf n + 1) := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by linarith)
    have : ((2 * n ^ 25 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this
    linarith
  have h6 := third_le hy
  exact main_three tree law hn order coins q hq hsum c (fun x hx => h6.trans (yes x hx))
    (fun x hx => h6.trans (no x hx))

/-- Theorem 1, second statement, at error `1/3`. -/
theorem main_dense_third (tree : ExactTree) (law : CommonLaw) {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (19987 * 2 ^ n / (20000 * n)) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (19987 * 2 ^ n / (20000 * n)) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (2994149999 / 1000000000 : ℝ) * 2 ^ n < (c i).cost := by
  obtain ⟨hw128, hnw, -, hw110⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy : (2 : ℝ) ≤ 2 ^ n / (2 ^ 1000 * n) := by
    rw [le_div_iff₀ (by positivity)]
    have hnat : 2 * (2 ^ 1000 * n) ≤ 2 ^ n :=
      calc 2 * (2 ^ 1000 * n) ≤ 2 * (2 ^ 1000 * 2 ^ wOf n) := by gcongr
        _ = 2 ^ (1000 + 1 + wOf n) := by
          rw [pow_add, pow_succ 2 1000, mul_comm (2 ^ 1000) 2, mul_assoc]
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by linarith)
    have : ((2 * (2 ^ 1000 * n) : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  have h6 := third_le hy
  exact main_dense tree law hn order coins q hq hsum c (fun x hx => h6.trans (yes x hx))
    (fun x hx => h6.trans (no x hx))

end DenseMcsp
