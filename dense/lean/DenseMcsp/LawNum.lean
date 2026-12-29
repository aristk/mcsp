/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Statements
import DenseMcsp.Lemma9Num
import Mathlib.Tactic

set_option linter.unusedSectionVars false

/-!
# Numerics for the common law (§5.4 accounting)
-/

namespace DenseMcsp

theorem w_ge_128 {n : ℕ} (hn : 2 ^ 128 ≤ n) : 128 ≤ wOf n := by
  unfold wOf
  have h := Nat.clog_mono_right 2 hn
  rwa [Nat.clog_pow 2 128 (by norm_num)] at h

theorem n_le_pow_w (n : ℕ) : n ≤ 2 ^ wOf n := Nat.le_pow_clog (by norm_num) n

theorem pow_pred_w_lt {n : ℕ} (hn : 2 ^ 128 ≤ n) : 2 ^ (wOf n - 1) < n :=
  Nat.pow_pred_clog_lt_self 2 (lt_of_lt_of_le (by norm_num) hn)

theorem w_mul_le {w : ℕ} (hw : 128 ≤ w) : w * 2 ^ 110 ≤ 2 ^ (w - 1) := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [this, pow_succ 2 (k - 1)]
    have h2 : 2 ^ 110 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : (k + 1) * 2 ^ 110 = k * 2 ^ 110 + 2 ^ 110 := by ring
    generalize 2 ^ 110 = c at *
    generalize 2 ^ (k - 1) = d at *
    nlinarith

theorem w_mul_lt_n {n : ℕ} (hn : 2 ^ 128 ≤ n) : wOf n * 2 ^ 110 < n :=
  lt_of_le_of_lt (w_mul_le (w_ge_128 hn)) (pow_pred_w_lt hn)

/-- The layout of the table: `n = (a₁ + b₁) + (a₂ + b₂)` with `a₂ + b₂ = w + 10u` row bits. -/
structure Lay (n u a₁ b₁ a₂ b₂ : ℕ) : Prop where
  hn : 2 ^ 128 ≤ n
  hu : 40 ≤ u
  huw : u ≤ wOf n
  hb₁ : b₁ = 2 * wOf n
  hrow : a₂ + b₂ = wOf n + 10 * u
  hb₂ : b₂ ≤ 2 * wOf n ∧ (b₂ = 2 * wOf n ∨ a₂ = 0)
  hsum : (a₁ + b₁) + (a₂ + b₂) = n

namespace Lay

variable {n u a₁ b₁ a₂ b₂ : ℕ} (h : Lay n u a₁ b₁ a₂ b₂)
include h

theorem w128 : 128 ≤ wOf n := w_ge_128 h.hn

theorem nw : wOf n * 2 ^ 110 < n := w_mul_lt_n h.hn

/-- Plenty of room: `n ≥ 112 w`. -/
theorem n112 : 112 * wOf n ≤ n := by
  have h1 := h.nw
  have h2 : 112 ≤ 2 ^ 110 := by
    calc 112 ≤ 2 ^ 7 := by norm_num
      _ ≤ 2 ^ 110 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  nlinarith [h.w128]

theorem mu_ge : 100 * wOf n ≤ a₁ + b₁ := by
  have := h.n112
  have := h.huw
  have := h.hsum
  have := h.hrow
  omega

end Lay

section Real

variable {n w u μ : ℕ}

theorem E1 (hn : n = μ + (w + 10 * u)) (hnw : (n : ℝ) ≤ 2 ^ w) (hw : 6 ≤ w)
    (hn0 : (0 : ℝ) < n) :
    8 * (2 : ℝ) ^ μ / 2 ^ (2 * w) ≤ (1 / 2 ^ u) * (2 ^ n / n) / 8 := by
  have hpow : (2 : ℝ) ^ n = 2 ^ μ * 2 ^ (w + 10 * u) := by rw [hn, pow_add]
  have key : 64 * (2 : ℝ) ^ u * n ≤ 2 ^ (w + 10 * u) * 2 ^ (2 * w) := by
    calc 64 * (2 : ℝ) ^ u * n ≤ 64 * 2 ^ u * 2 ^ w := by gcongr
      _ = 2 ^ (6 + u + w) := by
          rw [show (64 : ℝ) = 2 ^ 6 by norm_num, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (w + 10 * u + 2 * w) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by rw [pow_add]
  have hM : (0 : ℝ) < 2 ^ μ := by positivity
  rw [div_le_iff₀ (by positivity), hpow]
  have : 1 / (2 : ℝ) ^ u * (2 ^ μ * 2 ^ (w + 10 * u) / n) / 8 * 2 ^ (2 * w) =
      2 ^ μ * (2 ^ (w + 10 * u) * 2 ^ (2 * w)) / (8 * 2 ^ u * n) := by
    field_simp
  rw [this, le_div_iff₀ (by positivity)]
  nlinarith [mul_pos hM hM]

theorem E2 (hn : 3 * w + 5 ≤ n) (huw : u ≤ w) (hn0 : (0 : ℝ) < n) :
    3 * (2 : ℝ) ^ (2 * w) / n * 2 ^ (n - 3 * w - 5) ≤ (3 / 32) * (1 / 2 ^ u) * (2 ^ n / n) := by
  have h1 : (2 : ℝ) ^ n = 2 ^ (n - 3 * w - 5) * 2 ^ (3 * w + 5) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (2 : ℝ) ^ u ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) huw
  have h3 : (2 : ℝ) ^ (3 * w + 5) = 2 ^ w * 2 ^ (2 * w) * 32 := by
    rw [show 3 * w + 5 = w + 2 * w + 5 by ring, pow_add, pow_add]; norm_num
  rw [h1, h3]
  have hp : (0 : ℝ) < 2 ^ (n - 3 * w - 5) := by positivity
  have hq : (0 : ℝ) < 2 ^ (2 * w) := by positivity
  have hr : (0 : ℝ) < 2 ^ w := by positivity
  have hs : (0 : ℝ) < 2 ^ u := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
  have : 3 / 32 * (1 / (2 : ℝ) ^ u) * (2 ^ (n - 3 * w - 5) * (2 ^ w * 2 ^ (2 * w) * 32) / n) * n =
      3 * (2 ^ (n - 3 * w - 5) * 2 ^ w * 2 ^ (2 * w)) / 2 ^ u := by
    field_simp
  rw [this, le_div_iff₀ hs]
  nlinarith [mul_pos (mul_pos hp hr) hq]

theorem E3 (hn : n = μ + (w + 10 * u)) (hnw : (n : ℝ) ≤ 2 ^ w) (hu : 40 ≤ u) (hn0 : (0 : ℝ) < n) :
    ((2 : ℝ) ^ (7 * u + 50) + 12) * 2 ^ μ ≤ (1 / 2) * (1 / 2 ^ u) * (2 ^ n / n) := by
  have hpow : (2 : ℝ) ^ n = 2 ^ μ * 2 ^ (w + 10 * u) := by rw [hn, pow_add]
  have h1 : (2 : ℝ) ^ (7 * u + 50) + 12 ≤ 2 ^ (9 * u - 1) := by
    have h2 : (2 : ℝ) ^ (7 * u + 51) ≤ 2 ^ (9 * u - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (7 * u + 51) = 2 * 2 ^ (7 * u + 50) := by rw [pow_succ]; ring
    have h4 : (12 : ℝ) ≤ 2 ^ (7 * u + 50) := by
      calc (12 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (7 * u + 50) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hM : (0 : ℝ) < 2 ^ μ := by positivity
  have hs : (0 : ℝ) < 2 ^ u := by positivity
  rw [hpow]
  have e : 1 / 2 * (1 / (2 : ℝ) ^ u) * (2 ^ μ * 2 ^ (w + 10 * u) / n) =
      2 ^ μ * 2 ^ (w + 10 * u) / (2 * 2 ^ u * n) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  have hk : (2 : ℝ) * 2 ^ u * n ≤ 2 * 2 ^ u * 2 ^ w := by gcongr
  have h5 : (2 : ℝ) * 2 ^ u * 2 ^ w * 2 ^ (9 * u - 1) = 2 ^ (w + 10 * u) := by
    rw [show w + 10 * u = 1 + u + w + (9 * u - 1) by omega, pow_add, pow_add, pow_add, pow_one]
  calc ((2 : ℝ) ^ (7 * u + 50) + 12) * 2 ^ μ * (2 * 2 ^ u * n)
      ≤ 2 ^ (9 * u - 1) * 2 ^ μ * (2 * 2 ^ u * 2 ^ w) := by gcongr
    _ = 2 ^ μ * (2 * 2 ^ u * 2 ^ w * 2 ^ (9 * u - 1)) := by ring
    _ = 2 ^ μ * 2 ^ (w + 10 * u) := by rw [h5]

theorem E4 {d B M Y L ℓ θ σ Δ : ℝ} (hY : Y = M * B) (hn0 : 0 < (n : ℝ))
    (hΔ1 : Δ < 1) (hΔ0 : 0 ≤ Δ) (hθ : 0 < θ)
    (hρ : 0 < σ - Δ - 8 * θ) (hσ : σ ≤ 1) (hM : 0 < M) (hB : 0 < B)
    (hd : d ≤ (σ - Δ - 4 * θ) * M) (hℓ : ℓ = n * (1 - Δ)) (hL : (n : ℝ) ≤ θ * L) (hL0 : 0 < L)
    :
    d * B * (1 / ℓ + 2 / L) ≤ (σ - 2 * θ) * (Y / n) := by
  have hℓ0 : 0 < ℓ := by rw [hℓ]; exact mul_pos hn0 (sub_pos.mpr hΔ1)
  have hs0 : 0 ≤ σ - Δ - 4 * θ := by linarith
  have h1 : d * B ≤ (σ - Δ - 4 * θ) * Y := by
    rw [hY]; nlinarith
  have h2 : (σ - Δ - 4 * θ) / ℓ ≤ (σ - 4 * θ) / n := by
    rw [hℓ, div_le_div_iff₀ (mul_pos hn0 (by linarith [hΔ1])) hn0]
    nlinarith [mul_nonneg (mul_nonneg hn0.le hΔ0) (by linarith : (0 : ℝ) ≤ 1 - σ + 4 * θ)]
  have h3 : 2 / L ≤ 2 * θ / n := by
    rw [div_le_div_iff₀ hL0 hn0]; nlinarith
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have h4 : (σ - Δ - 4 * θ) * (2 / L) ≤ 2 * θ / n :=
    calc _ ≤ 1 * (2 / L) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 2 * θ / n := by linarith [h3]
  calc d * B * (1 / ℓ + 2 / L) ≤ ((σ - Δ - 4 * θ) * Y) * (1 / ℓ + 2 / L) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Y * ((σ - Δ - 4 * θ) / ℓ + (σ - Δ - 4 * θ) * (2 / L)) := by ring
    _ ≤ Y * ((σ - 4 * θ) / n + 2 * θ / n) := mul_le_mul_of_nonneg_left (add_le_add h2 h4) hY0
    _ = (σ - 2 * θ) * (Y / n) := by ring

end Real

namespace Lay

variable {n u a₁ b₁ a₂ b₂ : ℕ} (h : Lay n u a₁ b₁ a₂ b₂)
include h

theorem nR_le : (n : ℝ) ≤ 2 ^ wOf n := by exact_mod_cast n_le_pow_w n

theorem nR_pos : (0 : ℝ) < n := by
  have : 0 < n := lt_of_lt_of_le (by positivity) h.hn
  exact_mod_cast this

theorem two_w_lt : (2 : ℝ) ^ wOf n ≤ 2 * n := by
  have h1 := pow_pred_w_lt h.hn
  have h2 : 2 ^ wOf n = 2 * 2 ^ (wOf n - 1) := by
    rw [← pow_succ']; congr 1; have := h.w128; omega
  have h3 : 2 ^ wOf n ≤ 2 * n := by omega
  exact_mod_cast h3

theorem mu_eq : n = (a₁ + b₁) + (wOf n + 10 * u) := by
  have := h.hsum; have := h.hrow; omega

theorem ell_ge : n ≤ 2 * (n - 3 * wOf n - 5) := by
  have := h.n112; have := h.w128; omega

end Lay

set_option maxHeartbeats 1600000 in
theorem gate_count_le {n u a₁ b₁ a₂ b₂ g₁ g₂ d c : ℕ} (σ : ℝ) (h : Lay n u a₁ b₁ a₂ b₂)
    (hσ1 : σ ≤ 1) (hρ : 0 < rho n u σ)
    (hg₁ : 2 ^ b₁ ≤ (g₁ + 1) * (n - 3 * wOf n - 5) ∧ g₁ * (n - 3 * wOf n - 5) < 2 ^ b₁)
    (hg₂ : 2 ^ b₂ ≤ (g₂ + 1) * (n - 3 * wOf n - 5) ∧ g₂ * (n - 3 * wOf n - 5) < 2 ^ b₂)
    (hd : (d : ℝ) ≤ (rho n u σ + 4 * theta u) * 2 ^ (a₁ + b₁))
    (hc : (c : ℝ) ≤ 2 ^ (7 * u + 50) * 2 ^ (a₁ + b₁)) :
    (((2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ (n - 3 * wOf n - 5) +
        (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) + (a₂ + b₂) +
      (2 * 2 ^ a₂ + 2 * 2 ^ b₂ + (g₂ + 1) * 2 ^ (n - 3 * wOf n - 5) +
        d * (2 ^ a₂ * (g₂ + 1) + 2 ^ a₂)) + c + (2 * 2 ^ (a₁ + b₁) + 2 ^ (a₁ + b₁) + 2 ^ (a₁ + b₁)) : ℕ) : ℝ) ≤
      σ * 2 ^ n / n := by
  unfold rho at hρ hd
  have hw128 : 128 ≤ wOf n := h.w128
  have hn112 : 112 * wOf n ≤ n := h.n112
  have hnR := h.nR_le
  have hn0 := h.nR_pos
  have hn2 := h.two_w_lt
  have hnμ := h.mu_eq
  have hrow := h.hrow
  have hb₁ := h.hb₁
  have huw := h.huw
  have hu := h.hu
  have hμ := h.mu_ge
  have hell := h.ell_ge
  generalize hw : wOf n = w at *
  -- nat facts
  have hℓ3 : 3 * w + 5 ≤ n := by omega
  have ha₁ : 2 * w ≤ a₁ := by omega
  have ha₂1 : a₂ ≤ a₁ := by omega
  have hb₂1 : b₂ ≤ a₁ := by have := h.hb₂.1; omega
  have hνB : w + 10 * u ≤ 11 * w := by omega
  have hnμ' : n = (a₁ + b₁) + (w + 10 * u) := by omega
  -- real quantities
  have hθdef : theta u = 1 / 2 ^ u := rfl
  set θ : ℝ := theta u with hθ
  have hθpos : 0 < θ := by rw [hθdef]; positivity
  set ℓ : ℕ := n - 3 * w - 5 with hℓdef
  have hℓR : (ℓ : ℝ) = n - 3 * w - 5 := by
    rw [hℓdef, show n - 3 * w - 5 = n - (3 * w + 5) by omega, Nat.cast_sub hℓ3]; push_cast; ring
  have hℓpos : (0 : ℝ) < ℓ := by
    rw [hℓR]; have : (3 * w + 5 : ℝ) < n := by exact_mod_cast (show 3 * w + 5 < n by omega)
    linarith
  have hnℓ : (n : ℝ) ≤ 2 * ℓ := by exact_mod_cast hell
  set A : ℝ := 2 ^ a₁ with hA
  set L : ℝ := 2 ^ (2 * w) with hL
  set M : ℝ := 2 ^ (a₁ + b₁) with hM
  set B : ℝ := 2 ^ (a₂ + b₂) with hB
  have hAL : M = A * L := by rw [hM, hA, hL, hb₁, pow_add]
  have hMB : M * B = 2 ^ n := by rw [hM, hB, ← pow_add]; congr 1; omega
  have hApos : 0 < A := by positivity
  have hLpos : 0 < L := by positivity
  have hMpos : 0 < M := by positivity
  have hBpos : 0 < B := by positivity
  have hLA : L ≤ A := pow_le_pow_right₀ (by norm_num) ha₁
  have hnL : (n : ℝ) ≤ θ * L := by
    rw [hθdef, hL]
    have h1 : (2 : ℝ) ^ u * 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc (n : ℝ) * 2 ^ u ≤ 2 ^ w * 2 ^ u := by gcongr
      _ = 2 ^ u * 2 ^ w := mul_comm _ _
      _ ≤ _ := h1
  have hnLw : (n : ℝ) ≤ L := by
    rw [hL]
    exact hnR.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hb₂L : (2 : ℝ) ^ b₂ ≤ L := pow_le_pow_right₀ (by norm_num) (by have := h.hb₂.1; omega)
  have hb₁L : (2 : ℝ) ^ b₁ = L := by rw [hb₁]
  -- the group counts
  have hgL : ∀ g : ℕ, (g : ℝ) * ℓ < L → (g : ℝ) + 1 ≤ 3 * L / n ∧ (g : ℝ) + 1 ≤ L / ℓ + 1 := by
    intro g hg
    have h1 : (g : ℝ) < L / ℓ := (lt_div_iff₀ hℓpos).2 hg
    have h2 : L / ℓ ≤ 2 * L / n := by
      rw [div_le_div_iff₀ hℓpos hn0]; nlinarith
    have h3 : 1 ≤ L / n := by rw [le_div_iff₀ hn0]; linarith
    refine ⟨?_, by linarith⟩
    have : 3 * L / n = 2 * L / n + L / n := by ring
    linarith
  have hg₁L : (g₁ : ℝ) * ℓ < L := by
    have := hg₁.2
    have h' : ((g₁ * (n - 3 * w - 5) : ℕ) : ℝ) < ((2 ^ b₁ : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    rw [hb₁L] at h'
    exact h'
  have hg₂L : (g₂ : ℝ) * ℓ < L := by
    have := hg₂.2
    have h' : ((g₂ * (n - 3 * w - 5) : ℕ) : ℝ) < ((2 ^ b₂ : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact lt_of_lt_of_le h' hb₂L
  obtain ⟨hg₁3, hg₁'⟩ := hgL g₁ hg₁L
  obtain ⟨hg₂3, hg₂'⟩ := hgL g₂ hg₂L
  have hg₂B : (g₂ : ℝ) * ℓ < 2 ^ b₂ := by
    have := hg₂.2
    have h' : ((g₂ * (n - 3 * w - 5) : ℕ) : ℝ) < ((2 ^ b₂ : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'
  -- the cost terms
  set X : ℝ := 2 ^ n / n with hX
  have hX0 : 0 ≤ X := by positivity
  set K2 : ℝ := 2 ^ ℓ with hK2
  have hK2pos : 0 < K2 := by positivity
  have e1 := E1 (n := n) (w := w) (u := u) (μ := a₁ + b₁) hnμ' hnR (by omega) hn0
  have e2 := E2 (n := n) (w := w) (u := u) hℓ3 huw hn0
  have e3 := E3 (n := n) (w := w) (u := u) (μ := a₁ + b₁) hnμ' hnR hu hn0
  set Δ : ℝ := (3 * w + 5) / n with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have hΔ1 : Δ < 1 := by
    rw [hΔ, div_lt_one hn0]; exact_mod_cast (show 3 * w + 5 < n by omega)
  have hℓΔ : (ℓ : ℝ) = n * (1 - Δ) := by rw [hℓR, hΔ]; field_simp; ring
  have hd' : (d : ℝ) ≤ (σ - Δ - 4 * θ) * M := by
    refine hd.trans (le_of_eq ?_); ring
  have hρ' : 0 < σ - Δ - 8 * θ := hρ
  have e4 := E4 (n := n) (d := d) (B := B) (M := M) (Y := 2 ^ n) (L := L) (ℓ := ℓ)
    (θ := θ) (σ := σ) (Δ := Δ) hMB.symm hn0 hΔ1 hΔ0 hθpos hρ' hσ1 hMpos hBpos hd' hℓΔ hnL hLpos
  rw [← hM, ← hL, ← hθdef, ← hX] at e1
  rw [← hL, ← hK2, ← hθdef, ← hX] at e2
  rw [← hM, ← hθdef, ← hX] at e3
  rw [← hX] at e4
  have hν : ((a₂ : ℝ) + b₂) = w + 10 * u := by exact_mod_cast hrow
  have hνle : ((a₂ : ℝ) + b₂) ≤ 11 * w := by rw [hν]; exact_mod_cast hνB
  -- bank terms
  have t1 : 2 * (2 : ℝ) ^ a₁ + 2 * 2 ^ b₁ ≤ 4 * A := by
    rw [hb₁L, ← hA]; linarith
  have t5 : 2 * (2 : ℝ) ^ a₂ + 2 * 2 ^ b₂ ≤ 4 * A := by
    have : (2 : ℝ) ^ a₂ ≤ A := pow_le_pow_right₀ (by norm_num) ha₂1
    have h2 : (2 : ℝ) ^ b₂ ≤ A := hb₂L.trans hLA
    linarith
  have t2 : ((g₁ : ℝ) + 1) * K2 ≤ (3 / 32) * θ * X := by
    refine le_trans (mul_le_mul_of_nonneg_right hg₁3 hK2pos.le) ?_
    exact e2
  have t6 : ((g₂ : ℝ) + 1) * K2 ≤ (3 / 32) * θ * X := by
    refine le_trans (mul_le_mul_of_nonneg_right hg₂3 hK2pos.le) ?_
    exact e2
  have hMℓ : M / ℓ ≤ 2 * M / n := by
    rw [div_le_div_iff₀ hℓpos hn0]; nlinarith [hMpos, hnℓ]
  have h2A : 2 * A ≤ 2 * M / n := by
    rw [le_div_iff₀ hn0]
    linarith [mul_le_mul_of_nonneg_left hnLw hApos.le, hAL]
  have hAM : M / L = A := by rw [hAL]; field_simp
  have hbank : A * ((g₁ : ℝ) + 1) + A ≤ M / ℓ + 2 * A := by
    have h1 : A * ((g₁ : ℝ) + 1) ≤ A * (L / ℓ + 1) := mul_le_mul_of_nonneg_left hg₁' hApos.le
    have h2 : A * (L / ℓ) = M / ℓ := by rw [hAL]; ring
    nlinarith
  have t3 : ((a₂ : ℝ) + b₂) * (A * ((g₁ : ℝ) + 1) + A) ≤ M := by
    have h4 : A * ((g₁ : ℝ) + 1) + A ≤ 4 * M / n := by
      have : 4 * M / n = 2 * M / n + 2 * M / n := by ring
      linarith
    have h5 : ((a₂ : ℝ) + b₂) * (A * ((g₁ : ℝ) + 1) + A) ≤ (11 * w) * (4 * M / n) :=
      mul_le_mul hνle h4 (by positivity) (by positivity)
    refine h5.trans ?_
    have h6 : (44 : ℝ) * w ≤ n := by exact_mod_cast (show 44 * w ≤ n by omega)
    rw [show (11 * (w : ℝ)) * (4 * M / n) = (44 * w) * M / n by ring, div_le_iff₀ hn0]
    nlinarith
  have t4 : ((a₂ : ℝ) + b₂) ≤ M := by
    have h1 : a₁ + b₁ < 2 ^ (a₁ + b₁) := Nat.lt_two_pow_self
    have h2 : ((a₁ + b₁ : ℕ) : ℝ) < ((2 ^ (a₁ + b₁) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    have h3 : ((a₂ : ℝ) + b₂) ≤ ((a₁ : ℝ) + b₁) := by
      have : a₂ + b₂ ≤ a₁ + b₁ := by omega
      exact_mod_cast this
    rw [hM]; linarith
  have hBeq : B = 2 ^ a₂ * 2 ^ b₂ := by rw [hB, ← pow_add]
  have hbase : (2 : ℝ) ^ a₂ * ((g₂ : ℝ) + 1) + 2 ^ a₂ ≤ B / ℓ + 2 * B / L + 2 := by
    have h1 : (g₂ : ℝ) < 2 ^ b₂ / ℓ := (lt_div_iff₀ hℓpos).2 hg₂B
    have h2 : (2 : ℝ) ^ a₂ * ((g₂ : ℝ) + 1) + 2 ^ a₂ ≤ B / ℓ + 2 * 2 ^ a₂ := by
      have : (2 : ℝ) ^ a₂ * g₂ ≤ 2 ^ a₂ * (2 ^ b₂ / ℓ) :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
      have h3 : (2 : ℝ) ^ a₂ * (2 ^ b₂ / ℓ) = B / ℓ := by rw [hBeq]; ring
      nlinarith
    have h4 : 2 * (2 : ℝ) ^ a₂ ≤ 2 * B / L + 2 := by
      rcases h.hb₂.2 with hb | ha
      · have : (2 : ℝ) ^ b₂ = L := by rw [hb, hw]
        have h5 : 2 * B / L = 2 * 2 ^ a₂ := by
          rw [hBeq, this]; field_simp
        linarith
      · rw [ha]; have : 0 ≤ 2 * B / L := by positivity
        norm_num; linarith
    linarith
  have hdM : (d : ℝ) ≤ M := by
    refine hd'.trans ?_
    have : σ - Δ - 4 * θ ≤ 1 := by linarith
    nlinarith
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have t7 : (d : ℝ) * (2 ^ a₂ * ((g₂ : ℝ) + 1) + 2 ^ a₂) ≤ (σ - 2 * θ) * X + 2 * M := by
    have h1 : (d : ℝ) * (2 ^ a₂ * ((g₂ : ℝ) + 1) + 2 ^ a₂) ≤ d * (B / ℓ + 2 * B / L + 2) :=
      mul_le_mul_of_nonneg_left hbase hd0
    have h2 : (d : ℝ) * (B / ℓ + 2 * B / L + 2) = d * B * (1 / ℓ + 2 / L) + 2 * d := by ring
    linarith
  have hc' : (c : ℝ) ≤ 2 ^ (7 * u + 50) * M := by rw [hM]; exact hc
  have hAML : 8 * A ≤ θ * X / 8 := by
    have : 8 * M / L = 8 * A := by rw [mul_div_assoc, hAM]
    rw [← this]; linarith [e1]
  have hθX : 0 ≤ θ * X := by positivity
  have hfin : σ * 2 ^ n / n = σ * X := by rw [hX]; ring
  rw [hfin]
  push_cast
  nlinarith [t1, t2, t3, t4, t5, t6, t7, hc', hAML, hθX, e3, hdM]

namespace Lay

variable {n u a₁ b₁ a₂ b₂ : ℕ} (h : Lay n u a₁ b₁ a₂ b₂)
include h

theorem s_ge : u + 26 ≤ (a₁ + b₁) - 13 * u - 14 := by
  have := h.mu_ge; have := h.huw; have := h.w128; omega

theorem mu_eq' : a₁ + b₁ = 13 * u + 14 + ((a₁ + b₁) - 13 * u - 14) := by
  have := h.mu_ge; have := h.huw; have := h.w128; omega

set_option maxHeartbeats 1600000 in
theorem alpha_le :
    (2 : ℝ) ^ (a₂ + b₂) * Real.exp (-2 * (2 * theta u * 2 ^ (a₁ + b₁)) ^ 2 / 2 ^ (a₁ + b₁)) +
      ((2 ^ (a₂ + b₂) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 ^ ((a₁ + b₁) - 13 * u - 14)) ≤ alpha n u := by
  have hw128 := h.w128
  have hn112 := h.n112
  have huw := h.huw
  have hu := h.hu
  have hsum := h.hsum
  have hrow := h.hrow
  have hμ := h.mu_ge
  have hn2 := h.two_w_lt
  have hn0 := h.nR_pos
  generalize hw : wOf n = w at *
  obtain ⟨s, hs⟩ : ∃ s, s = (a₁ + b₁) - 13 * u - 14 := ⟨_, rfl⟩
  rw [← hs]
  have hμs : a₁ + b₁ = 13 * u + 14 + s := by omega
  have hns : n = w + 23 * u + 14 + s := by omega
  have hs11 : 11 * w + 2 ≤ s := by omega
  -- the exponential
  have harg : -2 * (2 * theta u * 2 ^ (a₁ + b₁)) ^ 2 / (2 : ℝ) ^ (a₁ + b₁) =
      -((8 * 2 ^ (11 * u + 14 + s) : ℕ) : ℝ) := by
    rw [hμs]
    unfold theta
    push_cast
    field_simp
    ring
  rw [harg]
  have hk : 2 ^ s ≤ 8 * 2 ^ (11 * u + 14 + s) := by
    have : 2 ^ s ≤ 2 ^ (11 * u + 14 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hexp : Real.exp (-((8 * 2 ^ (11 * u + 14 + s) : ℕ) : ℝ)) ≤ (1 / 2 : ℝ) ^ (2 ^ s) :=
    (exp_neg_nat_le _).trans (half_pow_mono hk)
  have hB : ((2 ^ (a₂ + b₂) : ℕ) : ℝ) = 2 ^ (w + 10 * u) := by push_cast; rw [hrow]
  rw [hB, hrow]
  set a₀ : ℕ := 2 ^ s with ha₀
  have h1 : (2 : ℝ) ^ (w + 10 * u) * Real.exp (-((8 * 2 ^ (11 * u + 14 + s) : ℕ) : ℝ)) +
      2 ^ (w + 10 * u) * (1 / 2 : ℝ) ^ a₀ ≤ 2 ^ (w + 10 * u + 1) * (1 / 2 : ℝ) ^ a₀ := by
    have : (0 : ℝ) ≤ 2 ^ (w + 10 * u) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hexp this
    rw [pow_succ]; nlinarith
  refine h1.trans ?_
  -- compare with alpha
  unfold alpha
  set E : ℝ := 2 ^ n / (2 ^ (23 * u + 16) * n) with hE
  have hEle : E ≤ (a₀ : ℝ) / 2 := by
    rw [hE, div_le_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ w ≤ 2 * n := hn2
    have e : (a₀ : ℝ) / 2 * (2 ^ (23 * u + 16) * n) = 2 * 2 ^ (23 * u + 14 + s) * n := by
      rw [ha₀]; push_cast; ring
    have e2 : (2 : ℝ) ^ n = 2 ^ w * 2 ^ (23 * u + 14 + s) := by rw [hns]; ring
    rw [e, e2]
    have : (0 : ℝ) < 2 ^ (23 * u + 14 + s) := by positivity
    nlinarith
  have hνa : ((w + 10 * u + 1 : ℕ) : ℝ) ≤ (a₀ : ℝ) / 2 := by
    have h1 : s - 1 < 2 ^ (s - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : w + 10 * u + 1 ≤ 2 ^ (s - 1) := by omega
    have h4 : ((w + 10 * u + 1 : ℕ) : ℝ) ≤ ((2 ^ (s - 1) : ℕ) : ℝ) := by exact_mod_cast h3
    have h5 : (a₀ : ℝ) = 2 * ((2 ^ (s - 1) : ℕ) : ℝ) := by
      rw [ha₀]; exact_mod_cast h2
    rw [h5]; linarith
  have hfin : ((w + 10 * u + 1 : ℕ) : ℝ) - a₀ ≤ -E := by linarith
  have hr : (2 : ℝ) ^ (w + 10 * u + 1) * (1 / 2 : ℝ) ^ a₀ =
      (2 : ℝ) ^ (((w + 10 * u + 1 : ℕ) : ℝ) - a₀) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, one_div, inv_pow,
      div_eq_mul_inv]
  rw [hr]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hfin

end Lay

end DenseMcsp
