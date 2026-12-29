/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Threshold
import DenseMcsp.CountRare

/-!
# The sharper bound `(3 - 11w/n) D` of Theorem 1, assuming the wide law

The paper (§«Sharing a lookup across the outputs of a row») proves that, for `σ = 1` and `u = w`,
the common distribution of Theorem 3 also handles cells of codimension at most `ρ_* D` with
`ρ_* = 1 - (w + v + 16)/n` and `v = ⌈log₂ w⌉`. Here `main_three_wide` derives
`(3 - 11w/n) D` from `ExactTree` and `WideLaw`. `CommonLawWide` proves `WideLaw`
using a lookup shared across the outputs of a row. `MainWide` supplies both proofs.
-/

namespace DenseMcsp

open Finset Research.B2

/-- `ρ_* = 1 - (w + v + 16)/n`, `v = ⌈log₂ w⌉`. -/
noncomputable def rhoStar (n : ℕ) : ℝ := 1 - ((wOf n : ℝ) + Nat.clog 2 (wOf n) + 16) / n

/-- The wide form of Theorem 3 at `σ = 1`, `u = w` (paper, `eq:wide-rho`). -/
def WideLaw : Prop :=
  ∀ n : ℕ, 2 ^ 128 ≤ n →
    ∃ ν : Table n → ℝ, (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧
      (∀ x, 0 < ν x → MCSP x (sOf n 1)) ∧
      ∀ E : System (Bits n), (E.length : ℝ) ≤ rhoStar n * 2 ^ n →
        (1 - alpha n (wOf n)) * U (InCell E) ≤ mass ν (InCell E)

/-- `16 ⌈log₂ w⌉ ≤ w` for `w ≥ 128`. -/
theorem clog_w_le {w : ℕ} (hw : 128 ≤ w) : 16 * Nat.clog 2 w ≤ w := by
  have h1 : w ≤ 2 ^ Nat.clog 2 w := Nat.le_pow_clog (by norm_num) w
  have h2 : 2 ^ (Nat.clog 2 w).pred < w := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hk7 : 7 ≤ Nat.clog 2 w := by
    by_contra hlt
    push Not at hlt
    have : 2 ^ Nat.clog 2 w ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have grow : ∀ m, 7 ≤ m → 16 * (m + 1) ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  rcases Nat.eq_or_lt_of_le hk7 with h | h
  · rw [← h]; omega
  · have := grow (Nat.clog 2 w - 1) (by omega)
    have e : Nat.clog 2 w - 1 + 1 = Nat.clog 2 w := by omega
    rw [e] at this
    simp only [Nat.pred_eq_sub_one] at h2
    omega

/-- The gate bound before rounding the loss in Theorem 1. -/
noncomputable def wideBudget (n : ℕ) : ℝ := (9 * rhoStar n - 6 - 1 / (n : ℝ)) * 2 ^ n

/-- Rounding the loss to 11w/n leaves room for one output complement. -/
theorem wide_slack {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    (3 - 11 * (wOf n : ℝ) / n) * 2 ^ n + 1 ≤ wideBudget n := by
  obtain ⟨hw, _, _, _⟩ := w_facts hn
  have hw' : (128 : ℝ) ≤ wOf n := by exact_mod_cast hw
  have hv : 16 * (Nat.clog 2 (wOf n) : ℝ) ≤ wOf n := by exact_mod_cast clog_w_le hw
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy : (1 : ℝ) ≤ 2 ^ n / n := by
    rw [le_div_iff₀ hn0, one_mul]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h : (1 : ℝ) ≤ 2 * wOf n - 9 * Nat.clog 2 (wOf n) - 145 := by linarith
  have hs := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2 : ℝ) ^ n / n)
  have he : wideBudget n = (3 - 11 * (wOf n : ℝ) / n) * 2 ^ n +
      (2 * wOf n - 9 * Nat.clog 2 (wOf n) - 145) * (2 ^ n / n) := by
    unfold wideBudget rhoStar
    ring
  rw [he]
  linarith

/-- The common distribution has error at most 1/16 throughout the parameter range. -/
theorem exponent_ge_four {n u : ℕ} (hn : 2 ^ 128 ≤ n) (hu : u ≤ wOf n) :
    (4 : ℝ) ≤ (2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n) := by
  obtain ⟨hw, hnw, _, hlarge⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [le_div_iff₀ (by positivity), ← mul_assoc]
  have hnat : 4 * 2 ^ (23 * u + 16) * n ≤ 2 ^ n :=
    calc 4 * 2 ^ (23 * u + 16) * n ≤ 4 * 2 ^ (23 * u + 16) * 2 ^ wOf n :=
          Nat.mul_le_mul_left _ hnw
      _ = 2 ^ (23 * u + wOf n + 18) := by ring
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast hnat

/-- The transfer at the original advantage and size bound, before rounding either one. -/
theorem wide_threshold (tree : ExactTree) (law : WideLaw) {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      1 / 2 + alpha n (wOf n) / 2 ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      1 / 2 + alpha n (wOf n) / 2 ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ wideBudget n < (c i).cost := by
  obtain ⟨hw128, hnw, _, hw110⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h2w : (n : ℝ) ≤ 2 ^ wOf n := by exact_mod_cast hnw
  have hv16 := clog_w_le hw128
  have hDpos : (0 : ℝ) < 2 ^ n := by positivity
  have hs : sOf n 1 = 2 ^ n / n := by
    unfold sOf
    rw [one_mul, show ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_div_eq_div (2 ^ n) n
  obtain ⟨ν, hν0, hν1, hνY, hlaw⟩ := law n hn
  have hY : U (fun x : Table n => MCSP x (sOf n 1)) ≤ alpha n (wOf n) ^ 2 :=
    rare_bound n (wOf n) 1 hn one_pos le_rfl
  set b := wideBudget n with hbdef
  have hw128r : (128 : ℝ) ≤ (wOf n : ℝ) := by exact_mod_cast hw128
  have hv16r : 16 * (Nat.clog 2 (wOf n) : ℝ) ≤ (wOf n : ℝ) := by exact_mod_cast hv16
  have hv0 : 0 ≤ (Nat.clog 2 (wOf n) : ℝ) := by positivity
  have hwn' : 24 * (wOf n : ℝ) + 18 ≤ n := by
    have : 24 * wOf n + 18 ≤ n := by omega
    exact_mod_cast this
  set w : ℝ := (wOf n : ℝ) with hwdef
  set v : ℝ := (Nat.clog 2 (wOf n) : ℝ) with hvdef
  have hρ1 : rhoStar n ≤ 1 := by
    unfold rhoStar
    have : 0 ≤ (w + v + 16) / n := by positivity
    linarith
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ, h = ⌊rhoStar n * 2 ^ n⌋₊ := ⟨_, rfl⟩
  have hρe : rhoStar n = 1 - (w + v + 16) / n := rfl
  -- `D/n ≥ 2^100`
  have hDn : (2 : ℝ) ^ 100 ≤ 2 ^ n / n := by
    rw [le_div_iff₀ hn0]
    have : 2 ^ 100 * n ≤ 2 ^ n := by
      calc 2 ^ 100 * n ≤ 2 ^ 100 * 2 ^ wOf n := Nat.mul_le_mul_left _ hnw
        _ = 2 ^ (100 + wOf n) := by ring
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hy1 : (1 : ℝ) ≤ 2 ^ n / n := le_trans (one_le_pow₀ (by norm_num)) hDn
  have hρD : rhoStar n * 2 ^ n = (n - (w + v + 16)) * (2 ^ n / n) := by
    rw [hρe]; field_simp
  have hρD0 : 1 ≤ rhoStar n * 2 ^ n := by
    rw [hρD]
    have : (1 : ℝ) ≤ n - (w + v + 16) := by linarith
    nlinarith
  have hh_le : (h : ℝ) ≤ rhoStar n * 2 ^ n := by
    rw [hhdef]; exact Nat.floor_le (by linarith)
  have hh_gt : rhoStar n * 2 ^ n < h + 1 := by rw [hhdef]; exact Nat.lt_floor_add_one _
  -- Rounding the codimension down costs at most nine gates.
  have hb : b = 9 * (rhoStar n * 2 ^ n) - 6 * 2 ^ n - 2 ^ n / n := by
    rw [hbdef, wideBudget]
    ring
  have hgap : 2 ^ n / (2 * n) ≤ 9 * h - 6 * 2 ^ n - b := by
    have e2 : (2 : ℝ) ^ n / (2 * n) = (2 ^ n / n) / 2 := by field_simp
    rw [e2]
    have hy2 : (2 : ℝ) ^ 100 ≥ 100 := by norm_num
    linarith
  have hDcast : ((2 ^ n : ℕ) : ℝ) = 2 ^ n := by push_cast; ring
  have hh1 : 1 ≤ h := by
    rw [hhdef]; apply Nat.le_floor
    push_cast
    have : (1 : ℝ) ≤ n - (w + v + 16) := by linarith
    nlinarith [hρD]
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hhD : (h : ℝ) ≤ 2 ^ n := by
    have : rhoStar n * 2 ^ n ≤ 2 ^ n := by nlinarith [hρ1, hDpos]
    linarith
  -- `α ≤ 1/16`
  have hy4 := exponent_ge_four hn (le_refl (wOf n))
  have hα16 : alpha n (wOf n) ≤ 1 / 16 := by
    rw [← two_rpow_neg_four]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- `η_b < α²`
  have hη : Real.exp (-((9 * h - 6 * 2 ^ n - b) ^ 2 / (18 * h))) < alpha n (wOf n) ^ 2 := by
    rw [alpha_sq]
    apply Real.exp_lt_exp.2
    apply neg_lt_neg
    have gap0 : (0 : ℝ) < 2 ^ n / (2 * n) := by positivity
    have step1 : (2 ^ n / (2 * n)) ^ 2 / (18 * 2 ^ n) ≤
        (9 * h - 6 * 2 ^ n - b) ^ 2 / (18 * h) := by
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ gap0.le hgap 2) (by positivity)
      linarith
    have e2 : (2 ^ n / (2 * n) : ℝ) ^ 2 / (18 * 2 ^ n) = (1 / 72) * (2 ^ n / (n : ℝ) ^ 2) := by
      field_simp; ring
    have hn2 : (n : ℝ) ≤ 2 ^ wOf n := h2w
    have hlog : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have e1 : 2 * Real.log 2 * ((2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * wOf n + 16) * n)) =
        (2 * Real.log 2 * n / (2 : ℝ) ^ (23 * wOf n + 16)) * (2 ^ n / (n : ℝ) ^ 2) := by
      field_simp
    have hsmall : 2 * Real.log 2 * n / (2 : ℝ) ^ (23 * wOf n + 16) < 1 / 72 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h23 : (2 : ℝ) ^ (23 * wOf n + 16) = (2 ^ wOf n) ^ 23 * 65536 := by
        rw [pow_add, ← pow_mul, mul_comm (wOf n) 23]; norm_num
      have hnn : (n : ℝ) ≤ (2 ^ wOf n) ^ 23 := by
        calc (n : ℝ) ≤ 2 ^ wOf n := hn2
          _ ≤ (2 ^ wOf n) ^ 23 := by
            apply le_self_pow₀ (by exact one_le_pow₀ (by norm_num)) (by norm_num)
      rw [h23]
      nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
    have step2 : 2 * Real.log 2 * ((2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * wOf n + 16) * n)) <
        (2 ^ n / (2 * n) : ℝ) ^ 2 / (18 * 2 ^ n) := by
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right hsmall (by positivity)
    linarith
  have law' : ∀ E : System (Bits n), E.length ≤ h →
      (1 - alpha n (wOf n)) * U (InCell E) ≤ mass ν (InCell E) := by
    intro E hE
    apply hlaw E
    have : (E.length : ℝ) ≤ h := by exact_mod_cast hE
    linarith
  have key := transfer tree (D := 2 ^ n) Nat.one_le_two_pow order
    (fun x : Table n => MCSP x (sOf n 1)) ν (α := alpha n (wOf n)) (δ := alpha n (wOf n) / 2)
    (b := b) hh1 (alpha_pos n (wOf n)) hα16 hY hν0 hν1 hνY law' coins q hq hsum c
    (fun x hx => yes x (by rwa [hs] at hx))
    (fun x hx => no x (by rwa [hs] at hx))
    (by rw [hDcast]; have : (0 : ℝ) < 2 ^ n / (2 * n) := by positivity
        linarith)
    (by rw [hDcast]; exact hη)
  have pos : 0 < ∑ i ∈ coins, if b < (c i).cost then q i else 0 := by linarith
  exact exists_of_sum_pos pos

/-- Theorem 1, first statement, with the sharper loss `11w/n`. -/
theorem main_three_wide (tree : ExactTree) (law : WideLaw) {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (3 - 11 * (wOf n : ℝ) / n) * 2 ^ n < (c i).cost := by
  obtain ⟨_, _, hwn, _⟩ := w_facts hn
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
  obtain ⟨i, hi, hq', hc⟩ := wide_threshold tree law hn order coins q hq hsum c
    (fun x hx => le_trans (by linarith) (yes x hx))
    (fun x hx => le_trans (by linarith) (no x hx))
  exact ⟨i, hi, hq', by linarith [wide_slack hn]⟩

/-- Theorem 1, first statement, at error `1/3`, with the sharper loss `11w/n`. -/
theorem main_three_third_wide (tree : ExactTree) (law : WideLaw) {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (3 - 11 * (wOf n : ℝ) / n) * 2 ^ n < (c i).cost := by
  obtain ⟨hw128, hnw, -, hw110⟩ := w_facts hn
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
  exact main_three_wide tree law hn order coins q hq hsum c (fun x hx => h6.trans (yes x hx))
    (fun x hx => h6.trans (no x hx))

end DenseMcsp
