/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MaskLinear
import SuperlinearMcsp.Rounding

/-!
# A single coordinate permutation for all the masks

The same rows that approximate the mask pairs almost preserve weight
on the entire cube. Rounding them costs a factor of 29 in the distance.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Splice Neighbors

theorem rounds (n : ℕ) : Rounds n := by
  intro M x g hu hm hn
  obtain ⟨rows, hrows, hw⟩ := linearize M x g hu hm hn
  obtain ⟨f, hf⟩ := Rounding.round_linear_map ((2 : ℝ) ^ 12 * delta) rows hw
  refine ⟨f, ?_⟩
  intro b c hbc
  let L := Linearity.linearMap rows b
  have ht : (Nearest.hamming (b ∘ f) c : ℝ) ≤
      (Nearest.hamming L (b ∘ f) : ℝ) + (Nearest.hamming L c : ℝ) := by
    rw [Nearest.hamming_comm L (b ∘ f)]
    exact_mod_cast Nearest.hamming_triangle (b ∘ f) L c
  have h₁ : (Nearest.hamming L (b ∘ f) : ℝ) ≤ 29 * (2 ^ 12 * delta) * n := hf b
  have h₂ : (Nearest.hamming L c : ℝ) ≤ 2 ^ 12 * delta * n := hrows b c hbc
  rw [distance]
  linarith only [ht, h₁, h₂, mul_nonneg delta_pos.le (Nat.cast_nonneg (α := ℝ) n)]

end SuperlinearMcsp.Records
