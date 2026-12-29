/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.LawNum

set_option linter.unusedSectionVars false

namespace DenseMcsp

set_option maxHeartbeats 1600000 in
theorem gate_count_wide {n u a₁ b₁ a₂ b₂ g₁ c rowCost : ℕ} (h : Lay n u a₁ b₁ a₂ b₂) (huw' : u = wOf n)
    (hg₁ : 2 ^ b₁ ≤ (g₁ + 1) * (n - 3 * wOf n - 5) ∧ g₁ * (n - 3 * wOf n - 5) < 2 ^ b₁)
    (hc : (c : ℝ) ≤ 2 ^ (7 * u + 50) * 2 ^ (a₁ + b₁))
    (hrowc : (rowCost : ℝ) ≤ 2 ^ n / n * (1 - 1 / n)) :
    (((2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ (n - 3 * wOf n - 5) +
        (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) + (a₂ + b₂) + rowCost + c +
        (2 * 2 ^ (a₁ + b₁) + 2 ^ (a₁ + b₁) + 2 ^ (a₁ + b₁)) : ℕ) : ℝ) ≤ 2 ^ n / n := by
  have hw128 : 128 ≤ wOf n := h.w128
  have hn112 : 112 * wOf n ≤ n := h.n112
  have hnR := h.nR_le
  have hn0 := h.nR_pos
  have hn2 := h.two_w_lt
  have hnμ := h.mu_eq
  have hrowL := h.hrow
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
  obtain ⟨hg₁3, hg₁'⟩ := hgL g₁ hg₁L
  -- the cost terms
  set X : ℝ := 2 ^ n / n with hX
  have hX0 : 0 ≤ X := by positivity
  set K2 : ℝ := 2 ^ ℓ with hK2
  have hK2pos : 0 < K2 := by positivity
  have e1 := E1 (n := n) (w := w) (u := u) (μ := a₁ + b₁) hnμ' hnR (by omega) hn0
  have e2 := E2 (n := n) (w := w) (u := u) hℓ3 huw hn0
  have e3 := E3 (n := n) (w := w) (u := u) (μ := a₁ + b₁) hnμ' hnR hu hn0
  rw [← hM, ← hL, ← hθdef, ← hX] at e1
  rw [← hL, ← hK2, ← hθdef, ← hX] at e2
  rw [← hM, ← hθdef, ← hX] at e3
  have hν : ((a₂ : ℝ) + b₂) = w + 10 * u := by exact_mod_cast hrowL
  have hνle : ((a₂ : ℝ) + b₂) ≤ 11 * w := by rw [hν]; exact_mod_cast hνB
  -- bank terms
  have t1 : 2 * (2 : ℝ) ^ a₁ + 2 * 2 ^ b₁ ≤ 4 * A := by
    rw [hb₁L, ← hA]; linarith
  have t2 : ((g₁ : ℝ) + 1) * K2 ≤ (3 / 32) * θ * X := by
    refine le_trans (mul_le_mul_of_nonneg_right hg₁3 hK2pos.le) ?_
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
  have hc' : (c : ℝ) ≤ 2 ^ (7 * u + 50) * M := by rw [hM]; exact hc
  have hAML : 8 * A ≤ θ * X / 8 := by
    have : 8 * M / L = 8 * A := by rw [mul_div_assoc, hAM]
    rw [← this]; linarith [e1]
  have hθX : 0 ≤ θ * X := by positivity
  have hθn : θ * X ≤ X / n := by
    rw [hθdef, huw']
    have h1 : (1 : ℝ) / 2 ^ w ≤ 1 / n := one_div_le_one_div_of_le hn0 hnR
    calc 1 / (2 : ℝ) ^ w * X ≤ 1 / n * X := mul_le_mul_of_nonneg_right h1 hX0
      _ = X / n := by ring
  push_cast
  rw [← hA, ← hM, ← hK2]
  have k1 : (c : ℝ) + 6 * M ≤ θ * X / 2 := by nlinarith [hc', e3, hMpos]
  have k2 : 4 * A ≤ θ * X / 16 := by linarith [hAML]
  have k3 : 2 * A + 2 * 2 ^ b₁ ≤ 4 * A := by rw [hb₁L]; linarith [hLA]
  have k4 : X * (1 - 1 / (n : ℝ)) = X - X / n := by ring
  have k5 : 2 * A + 2 * 2 ^ b₁ + (↑g₁ + 1) * K2 + (↑a₂ + ↑b₂) * (A * (↑g₁ + 1) + A) + (↑a₂ + ↑b₂) + ↑c +
      (2 * M + M + M) ≤ 21 / 32 * (θ * X) := by linarith [t2, t3, t4, k1, k2, k3]
  linarith [k4, k5, hθX, hθn, hrowc]

end DenseMcsp
