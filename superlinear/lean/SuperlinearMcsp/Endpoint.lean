/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Claims

/-!
# A uniform superlinear bound up to inverse powers of n from the endpoints

The gap parameter m can vary independently at each length. The statement
applies simultaneously to all c with m ≤ c ≤ 1 - m.
-/

namespace SuperlinearMcsp.Endpoint

open Claims Research.B2 Filler

variable {τ σ m : ℝ} {n : ℕ}

theorem log_margin (B : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (B : ℝ) * n.log2 ≤ (n : ℝ) ^ ρ := by
  obtain ⟨d, k, hd, he⟩ := Roots.absorb hρ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := Growth.polylog_absorbed B 1 d hd
  refine ⟨max k (2 ^ N), ?_⟩
  intro n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2 ^ N) (by omega)
  have hc := hN n.log2 ((Nat.le_log2 hn'.ne').mpr (by omega))
  rw [pow_one] at hc
  have hu := he n (by omega)
  rw [one_mul] at hu
  exact le_trans (by exact_mod_cast (Nat.mul_le_mul_left B (Nat.le_succ n.log2)).trans hc) hu

theorem absorb (hn : 0 < n) (hm : 1 ≤ m * (n : ℝ) ^ τ) (σ : ℝ) :
    (n : ℝ) ^ (σ - τ) ≤ m * (n : ℝ) ^ σ := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_sub hp]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ τ)).mpr
  rw [mul_right_comm]
  exact le_mul_of_one_le_left (by positivity) hm

def Near : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∀ τ : ℝ, 0 < τ → τ < 1 → τ < σ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c m : ℝ,
      0 < m → m ≤ c → m ≤ 1 - c → 1 ≤ m * (n : ℝ) ^ τ →
      ∀ (idx : Fin (2 ^ n) ≃ Bits n) (outer : Circuit (2 ^ n)),
        Solves n c m idx outer →
        lam / 32 * (2 : ℝ) ^ n * (n : ℝ) ^ (σ - τ) ≤ outer.cost

theorem near (hu : Uniform) : Near := by
  obtain ⟨σ, hs, B, k, h⟩ := hu
  refine ⟨σ, hs, ?_⟩
  intro τ _ ht _
  obtain ⟨N, hN⟩ := log_margin B (sub_pos.mpr ht)
  refine ⟨max 1 (max k N), ?_⟩
  intro n hn c m hm hmc hm₁ hscale idx outer hsolves
  have hp : 0 < n := by omega
  have he := absorb hp hscale 1
  rw [Real.rpow_one] at he
  have hmarg := le_trans (hN n (by omega)) he
  refine le_trans ?_ (h n (by omega) c m hm hmc hm₁ hmarg idx outer hsolves)
  calc
    _ ≤ lam / 32 * (2 : ℝ) ^ n * (m * (n : ℝ) ^ σ) :=
      mul_le_mul_of_nonneg_left (absorb hp hscale σ)
        (mul_nonneg (div_nonneg lam_pos.le (by norm_num)) (by positivity))
    _ = _ := by ring

end SuperlinearMcsp.Endpoint
