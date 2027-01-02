/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnCircuit
import SuperlinearMcsp.NearBoundary

/-!
# From a finite lookup budget to the actual threshold

The address permutation is chosen before the input bits. For any integers
meeting the stated gate-count inequalities, the construction works at the
floor of the real threshold, including nonintegral thresholds.
-/

namespace SuperlinearMcsp.ColumnUpper

open Filler NearBoundary ColumnCost

variable {a b g l r n k w F N limit K : ℕ}

theorem finite (room : 2 ^ b ≤ (g + 1) * l)
    (hn : a + b + r = n) (hk : k = 2 ^ (a + b)) (hN : N = k * 2 ^ r)
    (hc : k * w + F + k * w ≤ N) (hlim : total a b g l r w F ≤ limit) :
    ∃ idx : Fin N ≃ Bits n, LowOnPermutations idx k w F limit := by
  subst n N k
  refine ⟨ColumnCircuit.index (w := w) (F := F) (h := a + b) (r := r) hc, ?_⟩
  intro f x hp
  obtain ⟨c, he, hs⟩ := ColumnCircuit.low (w := w) (F := F) (r := r) room hc f x hp
  exact ⟨c, he, hs.trans hlim⟩

theorem floor_cost {c : ℝ} (hn : 0 < n)
    (cost : ℕ)
    (hc : cost * n * n ≤ (k * w + F + k * n) * n + K * n.log2 * 2 ^ n)
    (hb : usedBits k w F + (k : ℝ) * n +
      (K : ℝ) * n.log2 * (2 : ℝ) ^ n / n ≤ c * (2 : ℝ) ^ n) :
    cost ≤ ⌊c * (2 : ℝ) ^ n / n⌋₊ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : (cost : ℝ) * n * n ≤ (usedBits k w F + (k : ℝ) * n) * n +
      (K : ℝ) * n.log2 * (2 : ℝ) ^ n := by
    unfold usedBits transmittedBits
    exact_mod_cast hc
  apply Nat.le_floor
  apply (le_div_iff₀ hn').mpr
  refine le_trans ?_ hb
  apply (mul_le_mul_iff_left₀ hn').mp
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hn')]
  exact hu

theorem at_floor {c : ℝ} (hn : 0 < n)
    (hh : a + b + r = n) (hk : k = 2 ^ (a + b))
    (hroom : 2 ^ b ≤ (g + 1) * l)
    (hc : k * w + F + k * w ≤ 2 ^ n)
    (hg : total a b g l r w F * n * n ≤
      (k * w + F + k * n) * n + K * n.log2 * 2 ^ n)
    (hb : usedBits k w F + (k : ℝ) * n +
      (K : ℝ) * n.log2 * (2 : ℝ) ^ n / n ≤ c * (2 : ℝ) ^ n) :
    ∃ idx : Fin (2 ^ n) ≃ Bits n,
      LowOnPermutations idx k w F ⌊c * (2 : ℝ) ^ n / n⌋₊ :=
  finite hroom hh hk (by rw [← hh, pow_add, hk]) hc (floor_cost hn _ hg hb)

end SuperlinearMcsp.ColumnUpper
