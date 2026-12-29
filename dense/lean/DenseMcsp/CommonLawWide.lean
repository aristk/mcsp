/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CommonLawNu
import DenseMcsp.ThresholdWide
import DenseMcsp.NuSeededWide
import DenseMcsp.GateCountWide
import DenseMcsp.WideRow

set_option linter.unusedSectionVars false

/-!
# The wide form of Theorem 3
-/

namespace DenseMcsp

theorem w_sq_le {w : ℕ} (hw : 128 ≤ w) : w ^ 2 * 2 ^ 20 ≤ 2 ^ (w - 1) := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [this, pow_succ 2 (k - 1)]
    have h2 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 * 2 ^ 20 ≤ (2 * k ^ 2) * 2 ^ 20 := Nat.mul_le_mul_right _ h2
      _ = 2 * (k ^ 2 * 2 ^ 20) := by ring
      _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k - 1) * 2 := by ring

theorem wp_of {n : ℕ} (hn : 2 ^ 128 ≤ n) : WP n (wOf n) (Nat.clog 2 (wOf n)) := by
  have hw := w_ge_128 hn
  refine ⟨hw, n_le_pow_w n, ?_, clog_w_le hw, Nat.le_pow_clog (by norm_num) _⟩
  have h1 := pow_pred_w_lt hn
  have h2 := w_sq_le hw
  omega

open Research.B2 Research.LookupBank Classical in
set_option maxHeartbeats 3200000 in
theorem law_core_wide {n u a₁ b₁ a₂ b₂ : ℕ} (h : Lay n u a₁ b₁ a₂ b₂) (huw' : u = wOf n) :
    ∃ ν : Table ((a₁ + b₁) + (a₂ + b₂)) → ℝ, (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧
      (∀ x, 0 < ν x → MCSP x (sOf n 1)) ∧
      ∀ E : System (Bits ((a₁ + b₁) + (a₂ + b₂))),
        (E.length : ℝ) ≤ rhoStar n * 2 ^ n →
          (1 - alpha n (wOf n)) * U (InCell E) ≤ mass ν (InCell E) := by
  have hWP := wp_of h.hn
  have hn0 := h.nR_pos
  have hsum := h.hsum
  have hs26 := h.s_ge
  have hμ := h.mu_eq'
  have hθpos : 0 < theta u := by unfold theta; positivity
  have hw := h.w128
  have hn112 := h.n112
  have hvw : Nat.clog 2 (wOf n) ≤ wOf n := hWP.v_le
  have hnR := h.nR_le
  set w := wOf n with hwdef
  set v := Nat.clog 2 w with hvdef
  set s : ℕ := (a₁ + b₁) - 13 * u - 14 with hs
  set θ : ℝ := theta u with hθ
  set M : ℝ := 2 ^ (a₁ + b₁) with hM
  have hMpos : 0 < M := by positivity
  have hθn : θ ≤ 1 / n := by
    rw [hθ]; unfold theta
    rw [huw']
    exact one_div_le_one_div_of_le hn0 hnR
  have hρdef : rhoStar n = 1 - ((w : ℝ) + v + 16) / n := rfl
  have hwvn : ((w : ℝ) + v + 16) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    have : (112 : ℝ) * w ≤ n := by exact_mod_cast hn112
    have hv' : (v : ℝ) ≤ w := by exact_mod_cast hvw
    have hw' : (128 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hρpos : 0 < rhoStar n := by rw [hρdef]; linarith
  have h4θ : 4 * θ ≤ 4 / n := by
    have := mul_le_mul_of_nonneg_left hθn (by norm_num : (0 : ℝ) ≤ 4)
    calc 4 * θ ≤ 4 * (1 / n) := this
      _ = 4 / n := by ring
  have hρ4 : rhoStar n + 4 * θ ≤ 1 - ((w : ℝ) + v + 12) / n := by
    rw [hρdef]
    have : (4 : ℝ) / n = 4 / n := rfl
    have e : 1 - ((w : ℝ) + v + 16) / n + 4 / n = 1 - ((w : ℝ) + v + 12) / n := by ring
    linarith
  have hρ4' : 1 - ((w : ℝ) + v + 12) / n ≤ 1 := by
    have : 0 ≤ ((w : ℝ) + v + 12) / n := by positivity
    linarith
  have hρle : rhoStar n + 2 * θ ≤ 1 := by linarith
  set R : ℕ := ⌊(rhoStar n + 2 * θ) * M⌋₊ with hRdef
  have hRle : (R : ℝ) ≤ (rhoStar n + 2 * θ) * M := Nat.floor_le (by positivity)
  have hR : R ≤ 2 ^ (a₁ + b₁) := by
    refine Nat.floor_le_of_le ?_
    have : (rhoStar n + 2 * θ) * M ≤ 1 * M := mul_le_mul_of_nonneg_right hρle hMpos.le
    simpa [hM] using this
  obtain ⟨Ξ, i1, i2, i3, p, t, N, eN, enc, Am, Pm, c, hN, hpt, hcond, hPm, hc, hcb⟩ :=
    lemma9_inst' u s (a₁ + b₁) R h.hu hs26 hμ hR
  have hℓ3 : 3 * wOf n + 5 ≤ n := by omega
  have hℓ0 : 0 < n - 3 * wOf n - 5 := by omega
  have hX1 : 0 < 2 ^ b₁ := by positivity
  obtain ⟨room₁, hg₁⟩ := ceil_spec hX1 hℓ0
  set g₁ : ℕ := (2 ^ b₁ + (n - 3 * wOf n - 5) - 1) / (n - 3 * wOf n - 5) - 1 with hg₁def
  have hcardG : Fintype.card (Fin (a₂ + b₂) → ZMod 2) = 2 ^ (a₂ + b₂) := by simp
  let e : (Fin (a₂ + b₂) → ZMod 2) ≃ Fin (2 ^ (a₂ + b₂)) := Fintype.equivFinOfCardEq hcardG
  have hdR : ((p + t : ℕ) : ℝ) ≤ (rhoStar n + 4 * θ) * M := by
    have h1 : (((R + 2 ^ (12 * u + 15 + s) : ℕ) : ℝ)) ≤ (rhoStar n + 4 * θ) * M := by
      push_cast
      have h2 : (2 : ℝ) ^ (12 * u + 15 + s) = 2 * θ * M := by
        rw [hθ, hM]; unfold theta
        rw [hμ]; field_simp; ring
      rw [h2]; nlinarith
    exact (Nat.cast_le.mpr hpt).trans h1
  have hcR : (c : ℝ) ≤ 2 ^ (7 * u + 50) * 2 ^ (a₁ + b₁) := by exact_mod_cast hcb
  have hN' : N = 2 ^ (a₁ + b₁) := hN
  -- the row lookup
  have hrowa : a₂ + b₂ = 11 * w := by have := h.hrow; omega
  have hμn : n - 11 * w = a₁ + b₁ := by omega
  set d : ℕ := max (p + t) (2 ^ (a₁ + b₁ - 1)) with hd
  have hμ1 : 1 ≤ a₁ + b₁ := by have := h.mu_ge; omega
  have h2μ : 2 ^ (a₁ + b₁) = 2 * 2 ^ (a₁ + b₁ - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hd2 : 2 ^ (n - 11 * w) ≤ 2 * d := by
    rw [hμn, h2μ]
    have : 2 ^ (a₁ + b₁ - 1) ≤ d := le_max_right _ _
    omega
  have hptM : p + t ≤ 2 ^ (a₁ + b₁) := by
    have h1 : ((p + t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (a₁ + b₁) := by
      have : ((p + t : ℕ) : ℝ) ≤ M := by
        refine hdR.trans ?_
        nlinarith
      exact this
    exact_mod_cast h1
  have hdle : d ≤ 2 ^ (n - 11 * w) := by
    rw [hμn]
    refine max_le hptM ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : ((2 : ℝ) ^ (11 * w)) * M = 2 ^ n := by
    rw [hM, ← pow_add]; congr 1; omega
  have hdB : (d : ℝ) * 2 ^ (11 * w) ≤ 2 ^ n * (1 - ((w : ℝ) + v + 12) / n) := by
    have hBpos : (0 : ℝ) < 2 ^ (11 * w) := by positivity
    rcases le_total (p + t) (2 ^ (a₁ + b₁ - 1)) with hle | hle
    · have : d = 2 ^ (a₁ + b₁ - 1) := by rw [hd]; exact max_eq_right hle
      rw [this]
      have h3 : ((2 ^ (a₁ + b₁ - 1) : ℕ) : ℝ) = M / 2 := by
        have : (M : ℝ) = 2 * 2 ^ (a₁ + b₁ - 1) := by rw [hM]; exact_mod_cast h2μ
        push_cast; linarith
      rw [h3]
      have hx : ((w : ℝ) + v + 12) / n ≤ 1 / 2 := by
        have : ((w : ℝ) + v + 12) / n ≤ ((w : ℝ) + v + 16) / n := by gcongr; norm_num
        linarith
      have e : M / 2 * 2 ^ (11 * w) = 2 ^ n / 2 := by rw [← hB]; ring
      have hpn : (0 : ℝ) < 2 ^ n := by positivity
      rw [e]
      nlinarith
    · have : d = p + t := by rw [hd]; exact max_eq_left hle
      rw [this]
      calc ((p + t : ℕ) : ℝ) * 2 ^ (11 * w) ≤ (rhoStar n + 4 * θ) * M * 2 ^ (11 * w) :=
            mul_le_mul_of_nonneg_right hdR hBpos.le
        _ = (rhoStar n + 4 * θ) * 2 ^ n := by rw [← hB]; ring
        _ ≤ (1 - ((w : ℝ) + v + 12) / n) * 2 ^ n :=
            mul_le_mul_of_nonneg_right hρ4 (by positivity)
        _ = 2 ^ n * (1 - ((w : ℝ) + v + 12) / n) := by ring
  have hrc := hWP.rowcost_le hdle hdB
  have hrow : ∀ (ω : ((Fin (a₁ + b₁) → Bool) → (Fin (a₂ + b₂) → ZMod 2)) × (Fin (2 ^ (a₂ + b₂)) → Ξ) ×
        (Fin (2 ^ (a₂ + b₂)) → (Fin t → ZMod 2))) {A : Set (Table ((a₁ + b₁) + (a₂ + b₂)))} {k : ℕ},
      Store A k → ∀ rt : Fin (a₂ + b₂) → Table ((a₁ + b₁) + (a₂ + b₂)), (∀ i, rt i ∈ A) →
        Store (Set.range (fun (j : Fin (p + t)) (x : Bits ((a₁ + b₁) + (a₂ + b₂))) =>
          Tab.rowFn enc e ω (fun i => rt i x) j) ∪ A)
          (k + WCost w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v) (11 * w) d
            (wqq n w v + wmm n w v - 1)) := by
    intro ω A k hs rt hrt
    exact hWP.wide_row (by omega) hrowa hd2 (le_max_left _ _) (Tab.rowFn enc e ω) hs rt hrt
  have hgate := gate_count_wide (g₁ := g₁) (c := c) h huw' ⟨room₁, hg₁⟩ hcR hrc
  have hsz : (2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ (n - 3 * wOf n - 5) +
        (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) + (a₂ + b₂) +
      WCost w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v) (11 * w) d (wqq n w v + wmm n w v - 1) +
      c + (2 * 2 ^ (a₁ + b₁) + N + N) ≤ sOf n 1 := by
    unfold sOf
    apply Nat.le_floor
    rw [hN']
    have : (1 : ℝ) * 2 ^ n / n = 2 ^ n / n := by ring
    rw [this]
    exact hgate
  have hεd : 0 ≤ 2 * θ * M := by positivity
  have hε : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 ^ s) := by positivity
  have hq0 : ((⌊rhoStar n * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ (a₂ + b₂) + 2 * θ * M ≤ R + 1 := by
    have h1 : ((⌊rhoStar n * 2 ^ n⌋₊ : ℕ) : ℝ) ≤ rhoStar n * 2 ^ n := Nat.floor_le (by
      have : 0 ≤ rhoStar n := hρpos.le
      positivity)
    have h2 : (2 : ℝ) ^ n = M * 2 ^ (a₂ + b₂) := by rw [hM, ← pow_add, hsum]
    have h3 : ((⌊rhoStar n * 2 ^ n⌋₊ : ℕ) : ℝ) / 2 ^ (a₂ + b₂) ≤ rhoStar n * M := by
      rw [div_le_iff₀ (by positivity)]
      have h5 : rhoStar n * 2 ^ n = rhoStar n * M * 2 ^ (a₂ + b₂) := by rw [h2]; ring
      linarith
    have h4 : (rhoStar n + 2 * θ) * M < R + 1 := Nat.lt_floor_add_one _
    nlinarith
  have hαb := h.alpha_le
  obtain ⟨ν, h1, h2, h3, h4⟩ := nu_from_seeded_wide (a₁ := a₁) (b₁ := b₁) (a₂ := a₂) (b₂ := b₂)
    (g₁ := g₁) (l₁ := n - 3 * wOf n - 5) (c := c) (rowCost := WCost w (wl1 n w v) (wl2 n w v)
      (wqq n w v) (wmm n w v) (11 * w) d (wqq n w v + wmm n w v - 1))
    enc eN e Am Pm hPm hc room₁ hrow (sOf n 1) hsz R ⌊rhoStar n * 2 ^ n⌋₊ (2 * θ * M)
    ((1 / 2 : ℝ) ^ (2 ^ s)) (alpha n u) hεd hε hq0 hcond (by
      have := hαb
      simpa [hM, hθ, hs, hcardG] using this)
  refine ⟨ν, h1, h2, h3, fun E hE => ?_⟩
  rw [← huw']
  exact h4 E (Nat.le_floor hE)

open Research.B2 Classical in
/-- The wide form of Theorem 3 (`eq:wide-rho` of `dense-mcsp.tex`). -/
theorem wideLaw : WideLaw := by
  intro n hn
  have hw : 128 ≤ wOf n := w_ge_128 hn
  obtain ⟨a₁, b₁, a₂, b₂, h⟩ := lay_exists (u := wOf n) hn (by omega) le_rfl
  have hsum := h.hsum
  subst hsum
  exact law_core_wide h rfl

end DenseMcsp
