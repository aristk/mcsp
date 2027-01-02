/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Records

/-!
# No large family of triples can have many bad positions everywhere

The rounding statement concerns the cube alone. Once it is available,
the same permutation controls the unencoded, permuted and encoded masks.
The proof uses the unencoded representatives selected by the extension.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Neighbors Splice Disagreements
open scoped Classical

variable {n : ℕ}

def Rounds (n : ℕ) :=
  ∀ (M : Bits n → Bits n → Prop) (x g : Bits n → Bits n),
    Unions M (loss n) → (∀ s, M (x s) (g s)) →
    (∑ s, (Nearest.hamming s (x s) : ℝ)) ≤ (Fintype.card (Bits n) : ℝ) * delta * n →
    ∃ f : Equiv.Perm (Fin n), ∀ b c, M b c →
      (Disagreements.dist (b ∘ f) c : ℝ) ≤ 2 ^ 17 * (delta * n)

theorem distance (u v : Bits n) : Disagreements.dist u v = Nearest.hamming u v := by
  apply sum_congr rfl
  intro i _
  by_cases h : u i = v i <;> simp [h, bit]

variable {K W : Type*} [Fintype K] [Fintype W] [DecidableEq K] [DecidableEq W]
  [Nonempty K] [Nonempty W] {e : Fin n ≃ K × W} {addr : K ↪ Binary W}
  {τ : Fin 48 → Equiv.Perm W} {code : Code (Binary W) W} {u : Base (Fin n) K}
  {S : Finset (Pair (Fin n))} {s : S → Finset (S × S)}

set_option exponentiation.threshold 300
set_option maxRecDepth 4096

theorem good_row (rounds : Rounds n) (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : Separates code) (ht : 2 ^ 264 ≤ n)
    (lo : 2 ^ n ≤ S.card) (hi : S.card ≤ 2 ^ n * 2 ^ allowance n)
    (h : Triples S s (Masks e addr τ code u))
    (hedge : (2 ^ n) ^ 3 ≤ (2 ^ allowance n) ^ 10 * ∑ a, (s a).card) :
    ∃ a : S, (s a).Nonempty ∧ 2 ^ 22 * (bad e u a.val).card < Fintype.card K := by
  obtain ⟨F, x, g, hf, hn, hu, hg, hnear⟩ := h.extend ht lo hi hedge
  let M := generated (Masks e addr τ code u) F
  have raw (z : Bits n) : M (x z) (g z) := by
    obtain ⟨a, ha, heq⟩ := hg z
    exact ⟨a, ha, by rw [heq]; exact Or.inl ⟨rfl, rfl⟩⟩
  have perm (j : Fin 48) (z : Bits n) :
      M (x z ∘ inner e (τ j)) (g z ∘ inner e (τ j)) := by
    obtain ⟨a, ha, heq⟩ := hg z
    exact ⟨a, ha, by rw [heq]; exact Or.inr (Or.inl ⟨j, rfl, rfl⟩)⟩
  obtain ⟨f, hgood⟩ := rounds M x g hu raw hnear
  have hd : 0 ≤ delta * (n : ℝ) := mul_nonneg delta_pos.le (Nat.cast_nonneg _)
  have hn' : (∑ z, (Disagreements.dist z (x z) : ℝ)) ≤
      (Fintype.card (Bits n) : ℝ) * (delta * n) := by
    simp only [distance, ← mul_assoc]
    exact hnear
  obtain ⟨p, hp⟩ := common_word he hr e f hd x g hn' (fun z ↦ hgood _ _ (raw z))
    (fun j z ↦ hgood _ _ (perm j z))
  obtain ⟨a, ha⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le hf)
  refine ⟨a, hn a ha, small_bad (addr := addr) (τ := τ) hc p ?_⟩
  intro b c hbc
  rw [Fintype.card_fin]
  exact hp _ _ (hgood b c ⟨a, ha, hbc⟩)

end SuperlinearMcsp.Records
