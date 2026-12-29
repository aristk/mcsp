/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Lemma9Inst
import DenseMcsp.NuSeeded
import DenseMcsp.LawNum

set_option linter.unusedSectionVars false

/-!
# The distribution ν of Theorem 3 (assembly)
-/

namespace DenseMcsp

/-- Ceiling division as a group count: `(g+1) ℓ ≥ X` and `g ℓ < X`. -/
theorem ceil_spec {X ℓ : ℕ} (hX : 0 < X) (hℓ : 0 < ℓ) :
    X ≤ ((X + ℓ - 1) / ℓ - 1 + 1) * ℓ ∧ ((X + ℓ - 1) / ℓ - 1) * ℓ < X := by
  have hq := Nat.div_add_mod (X + ℓ - 1) ℓ
  have hr := Nat.mod_lt (X + ℓ - 1) hℓ
  rw [mul_comm] at hq
  have hq1 : 1 ≤ (X + ℓ - 1) / ℓ := by
    rw [Nat.one_le_div_iff hℓ]; omega
  have e : (X + ℓ - 1) / ℓ - 1 + 1 = (X + ℓ - 1) / ℓ := by omega
  have e2 : ((X + ℓ - 1) / ℓ - 1) * ℓ + ℓ = (X + ℓ - 1) / ℓ * ℓ := by
    rw [← Nat.succ_mul]; congr 1
  rw [e]
  generalize (X + ℓ - 1) / ℓ = q at *
  generalize (X + ℓ - 1) % ℓ = r at *
  generalize q * ℓ = z at *
  generalize (q - 1) * ℓ = y at *
  omega

open Research.B2 Classical in
set_option maxHeartbeats 3200000 in
theorem law_core {n u a₁ b₁ a₂ b₂ : ℕ} (σ : ℝ) (h : Lay n u a₁ b₁ a₂ b₂)
    (hσ1 : σ ≤ 1) (hρ : 0 < rho n u σ) :
    ∃ ν : Table ((a₁ + b₁) + (a₂ + b₂)) → ℝ, (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧
      (∀ x, 0 < ν x → MCSP x (sOf n σ)) ∧
      ∀ E : System (Bits ((a₁ + b₁) + (a₂ + b₂))),
        (E.length : ℝ) ≤ rho n u σ * 2 ^ n → (1 - alpha n u) * U (InCell E) ≤ mass ν (InCell E) := by
  have hn0 := h.nR_pos
  have hsum := h.hsum
  have hs26 := h.s_ge
  have hμ := h.mu_eq'
  have hθpos : 0 < theta u := by unfold theta; positivity
  have hΔ0 : 0 ≤ ((3 * wOf n + 5 : ℕ) : ℝ) / n := by positivity
  set s : ℕ := (a₁ + b₁) - 13 * u - 14 with hs
  set θ : ℝ := theta u with hθ
  set M : ℝ := 2 ^ (a₁ + b₁) with hM
  have hMpos : 0 < M := by positivity
  have hρle : rho n u σ + 2 * θ ≤ 1 := by
    unfold rho; push_cast at hΔ0 ⊢; linarith
  set R : ℕ := ⌊(rho n u σ + 2 * θ) * M⌋₊ with hRdef
  have hRle : (R : ℝ) ≤ (rho n u σ + 2 * θ) * M := Nat.floor_le (by positivity)
  have hR : R ≤ 2 ^ (a₁ + b₁) := by
    refine Nat.floor_le_of_le ?_
    have : (rho n u σ + 2 * θ) * M ≤ 1 * M := mul_le_mul_of_nonneg_right hρle hMpos.le
    simpa [hM] using this
  obtain ⟨Ξ, i1, i2, i3, p, t, N, eN, enc, Am, Pm, c, hN, hpt, hcond, hPm, hc, hcb⟩ :=
    lemma9_inst' u s (a₁ + b₁) R h.hu hs26 hμ hR
  have hℓ3 : 3 * wOf n + 5 ≤ n := by have := h.n112; have := h.w128; omega
  have hℓ0 : 0 < n - 3 * wOf n - 5 := by have := h.n112; have := h.w128; omega
  have hX1 : 0 < 2 ^ b₁ := by positivity
  have hX2 : 0 < 2 ^ b₂ := by positivity
  obtain ⟨room₁, hg₁⟩ := ceil_spec hX1 hℓ0
  obtain ⟨room₂, hg₂⟩ := ceil_spec hX2 hℓ0
  set g₁ : ℕ := (2 ^ b₁ + (n - 3 * wOf n - 5) - 1) / (n - 3 * wOf n - 5) - 1 with hg₁def
  set g₂ : ℕ := (2 ^ b₂ + (n - 3 * wOf n - 5) - 1) / (n - 3 * wOf n - 5) - 1 with hg₂def
  have hcardG : Fintype.card (Fin (a₂ + b₂) → ZMod 2) = 2 ^ (a₂ + b₂) := by simp
  let e : (Fin (a₂ + b₂) → ZMod 2) ≃ Fin (2 ^ (a₂ + b₂)) := Fintype.equivFinOfCardEq hcardG
  -- the size bound
  have hdR : ((p + t : ℕ) : ℝ) ≤ (rho n u σ + 4 * θ) * M := by
    have h1 : (((R + 2 ^ (12 * u + 15 + s) : ℕ) : ℝ)) ≤ (rho n u σ + 4 * θ) * M := by
      push_cast
      have h2 : (2 : ℝ) ^ (12 * u + 15 + s) = 2 * θ * M := by
        rw [hθ, hM]; unfold theta
        rw [hμ]; field_simp; ring
      rw [h2]; nlinarith
    exact (Nat.cast_le.mpr hpt).trans h1
  have hcR : (c : ℝ) ≤ 2 ^ (7 * u + 50) * 2 ^ (a₁ + b₁) := by exact_mod_cast hcb
  have hgate := gate_count_le (d := p + t) (c := c) σ h hσ1 hρ ⟨room₁, hg₁⟩ ⟨room₂, hg₂⟩ hdR hcR
  have hN' : N = 2 ^ (a₁ + b₁) := hN
  have hsz : (2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ (n - 3 * wOf n - 5) +
        (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) + (a₂ + b₂) +
      (2 * 2 ^ a₂ + 2 * 2 ^ b₂ + (g₂ + 1) * 2 ^ (n - 3 * wOf n - 5) +
        (p + t) * (2 ^ a₂ * (g₂ + 1) + 2 ^ a₂)) + c + (2 * 2 ^ (a₁ + b₁) + N + N) ≤ sOf n σ := by
    unfold sOf
    apply Nat.le_floor
    rw [hN']
    exact hgate
  have hεd : 0 ≤ 2 * θ * M := by positivity
  have hε : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ s) := by positivity
  have hq0 : ((⌊rho n u σ * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ (a₂ + b₂) + 2 * θ * M ≤ R + 1 := by
    have h1 : ((⌊rho n u σ * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ rho n u σ * 2 ^ n := Nat.floor_le (by
      have : 0 ≤ rho n u σ := hρ.le
      positivity)
    have h2 : (2 : ℝ) ^ n = M * 2 ^ (a₂ + b₂) := by rw [hM, ← pow_add, hsum]
    have h3 : ((⌊rho n u σ * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ (a₂ + b₂) ≤ rho n u σ * M := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : rho n u σ * 2 ^ n = rho n u σ * M * 2 ^ (a₂ + b₂) := by rw [h2]; ring
      linarith
    have h4 : (rho n u σ + 2 * θ) * M < R + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hαb := h.alpha_le
  obtain ⟨ν, h1, h2, h3, h4⟩ := nu_from_seeded (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (g₁ := g₁) (l₁ := n - 3 * wOf n - 5) (g₂ := g₂) (l₂ := n - 3 * wOf n - 5) (c := c)
    enc eN e Am Pm hPm hc room₁ room₂ (sOf n σ) hsz R ⌊rho n u σ * 2 ^ n⌋₊ (2 * θ * M)
    ((1 / 2 : ℝ) ^ (2 ^ s)) (alpha n u) hεd hε hq0 hcond (by
      have := hαb
      simpa [hM, hθ, hs, hcardG] using this)
  refine ⟨ν, h1, h2, h3, fun E hE => h4 E (Nat.le_floor hE)⟩

open Research.B2 Classical in
/-- `law_core` with the table size `n` itself. -/
theorem law_core_n {n u a₁ b₁ a₂ b₂ : ℕ} (σ : ℝ) (h : Lay n u a₁ b₁ a₂ b₂)
    (hσ1 : σ ≤ 1) (hρ : 0 < rho n u σ) :
    ∃ ν : Table n → ℝ, (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧
      (∀ x, 0 < ν x → MCSP x (sOf n σ)) ∧
      ∀ E : System (Bits n),
        (E.length : ℝ) ≤ rho n u σ * 2 ^ n → (1 - alpha n u) * U (InCell E) ≤ mass ν (InCell E) := by
  have hsum := h.hsum
  subst hsum
  exact law_core σ h hσ1 hρ

/-- The layout of a table of `n` bits used by the construction. -/
theorem lay_exists {n u : ℕ} (hn : 2 ^ 128 ≤ n) (hu : 40 ≤ u) (huw : u ≤ wOf n) :
    ∃ a₁ b₁ a₂ b₂, Lay n u a₁ b₁ a₂ b₂ := by
  have hw : 128 ≤ wOf n := w_ge_128 hn
  have h112 : 112 * wOf n ≤ n := by
    have h1 := w_mul_lt_n hn
    have h2 : 112 ≤ 2 ^ 110 := by
      calc 112 ≤ 2 ^ 7 := by norm_num
        _ ≤ 2 ^ 110 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    nlinarith
  refine ⟨n - (wOf n + 10 * u) - 2 * wOf n, 2 * wOf n, wOf n + 10 * u - min (wOf n + 10 * u) (2 * wOf n),
    min (wOf n + 10 * u) (2 * wOf n), ⟨hn, hu, huw, rfl, ?_, ?_, ?_⟩⟩
  · omega
  · refine ⟨min_le_right _ _, ?_⟩
    rcases le_total (wOf n + 10 * u) (2 * wOf n) with h | h
    · right; rw [min_eq_left h]; omega
    · left; rw [min_eq_right h]
  · omega

end DenseMcsp
