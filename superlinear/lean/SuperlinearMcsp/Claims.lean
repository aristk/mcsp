/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Filler
import SuperlinearMcsp.Roots

/-!
# Statements for the deterministic reduction

Sparse is the ordinary-circuit case of Lemma 2. Uniform allows c to depend
on the length. Fixed is the conclusion of Theorem 1. Each statement
quantifies over the full binary basis and uses the actual gate count.
-/

noncomputable section

namespace SuperlinearMcsp.Claims

open Tables Filler Research.B2
open scoped Classical

set_option exponentiation.threshold 300
set_option maxRecDepth 4096

def lam : ℝ := 1 / 2 ^ 272

theorem lam_pos : 0 < lam := by unfold lam; positivity

theorem small : lam ≤ 1 / 32 := by
  apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
  exact_mod_cast (show 32 ≤ (2 : ℕ) ^ 272 by decide)

def Admits (k w : ℕ) (R : Circuit (k * w + k * w)) :=
    (∀ x, Permuted k w x → R.eval x = true) ∧
    (Finset.univ.filter fun x : Bits (k * w + k * w) ↦ R.eval x = true).card ≤
      2 ^ (k * w + (k * w) / 2 ^ 264)

def Sparse : Prop :=
  ∃ c₀ σ : ℝ, 0 < c₀ ∧ 0 < σ ∧ ∃ h₀ : ℕ, ∀ h k w : ℕ, h₀ ≤ h → k = 2 ^ h →
    2 ^ 267 * h ≤ w → ∀ R : Circuit (k * w + k * w), Admits k w R →
    c₀ * k * (h : ℝ) ^ (1 + σ) ≤ ((R.cost + k * w : ℕ) : ℝ)

def Discrete (d h₀ : ℕ) : Prop :=
  ∀ h k w : ℕ, h₀ ≤ h → k = 2 ^ h → 2 ^ 267 * h ≤ w →
    ∀ R : Circuit (k * w + k * w), Admits k w R →
    k * h * 2 ^ (h.log2 / d) ≤ R.cost + k * w

theorem discrete (ht : Sparse) : ∃ d h₀ : ℕ, 0 < d ∧ Discrete d h₀ := by
  obtain ⟨c₀, σ, hc, hs, h₀, hR⟩ := ht
  obtain ⟨d, N, hd, he⟩ := Roots.absorb hs hc
  refine ⟨d, max 1 (max h₀ N), hd, ?_⟩
  intro h k w hh hk hw R ha
  have hp : (h : ℝ) ≠ 0 := by exact_mod_cast (show h ≠ 0 by omega)
  have hc' : ((k * h * 2 ^ (h.log2 / d) : ℕ) : ℝ) ≤ ((R.cost + k * w : ℕ) : ℝ) := by
    refine le_trans ?_ (hR h k w (by omega) hk hw R ha)
    rw [Nat.cast_mul, Nat.cast_mul, Real.rpow_add (by positivity : 0 < (h : ℝ)), Real.rpow_one]
    calc
      _ ≤ (k : ℝ) * h * (c₀ * (h : ℝ) ^ σ) :=
        mul_le_mul_of_nonneg_left (he h (by omega)) (by positivity)
      _ = _ := by ring
  exact_mod_cast hc'

def Solves (n : ℕ) (c m : ℝ) (idx : Fin (2 ^ n) ≃ Bits n) (outer : Circuit (2 ^ n)) :=
  SolvesGap idx outer ⌊c * (2 : ℝ) ^ n / n⌋₊ ⌊(c + lam * m) * (2 : ℝ) ^ n / n⌋₊

def UniformAt (σ : ℝ) : Prop :=
  ∃ B N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c m : ℝ,
    0 < m → m ≤ c → m ≤ 1 - c → (B : ℝ) * n.log2 ≤ m * n →
    ∀ (idx : Fin (2 ^ n) ≃ Bits n) (outer : Circuit (2 ^ n)), Solves n c m idx outer →
      lam / 32 * m * (2 : ℝ) ^ n * (n : ℝ) ^ σ ≤ outer.cost

def Uniform : Prop := ∃ σ : ℝ, 0 < σ ∧ UniformAt σ

def FixedAt (σ : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 → ∃ A : ℝ, 0 < A ∧
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (idx : Fin (2 ^ n) ≃ Bits n) (outer : Circuit (2 ^ n)),
        Solves n c (min c (1 - c)) idx outer →
        A * (2 : ℝ) ^ n * (n : ℝ) ^ σ ≤ outer.cost

def Fixed : Prop := ∃ σ : ℝ, 0 < σ ∧ FixedAt σ

theorem fixed_at {σ : ℝ} (hu : UniformAt σ) : FixedAt σ := by
  obtain ⟨B, N, h⟩ := hu
  intro c hc hc'
  have hm := lt_min hc (sub_pos.mpr hc')
  obtain ⟨k, hk⟩ := Roots.margin B hm
  have hpos : 0 < lam := lam_pos
  refine ⟨lam / 32 * min c (1 - c), by positivity, max k N, ?_⟩
  intro n hn
  exact h n (by omega) c _ hm (min_le_left _ _) (min_le_right _ _) (hk n (by omega))

theorem fixed (hu : Uniform) : Fixed := by
  obtain ⟨σ,hs,h⟩ := hu
  exact ⟨σ,hs,fixed_at h⟩

theorem enough (n h w : ℕ) (hh : h ≤ n) (hw : (n : ℝ) / (2 * lam) ≤ w) :
    2 ^ 267 * h ≤ w := by
  have hlo : (2 : ℝ) ^ 267 ≤ 1 / (2 * lam) := by
    have hpos : 0 < lam := lam_pos
    apply (le_div_iff₀ (by positivity : 0 < 2 * lam)).mpr
    rw [← mul_assoc, lam, ← mul_div_assoc, mul_one]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (show (2 : ℕ) ^ 267 * 2 ≤ 2 ^ 272 by decide)
  have hl : (2 : ℝ) ^ 267 * h ≤ (w : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ 267 * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)
      _ ≤ 1 / (2 * lam) * n := mul_le_mul_of_nonneg_right hlo (by positivity)
      _ = (n : ℝ) / (2 * lam) := by ring
      _ ≤ _ := hw
  exact_mod_cast hl

end SuperlinearMcsp.Claims
