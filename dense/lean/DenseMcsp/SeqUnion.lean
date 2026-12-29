/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.RankRows

set_option linter.unusedSectionVars false

/-!
# Sequential union bound

Seeds are chosen one stage at a time and a stage may fail with probability `ε` conditionally on
every earlier choice. The probability that some stage fails is at most `B ε`. This is the pattern
of the group selection (D1) and the stacking of copies (D3) in the proof of Lemma 9.
-/

namespace DenseMcsp

open Finset

variable {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ] [Inhabited Ξ] {B : ℕ}

theorem seq_union (bad : Fin B → (Fin B → Ξ) → Prop) [∀ i ξ, Decidable (bad i ξ)] (ε : ℝ)
    (h : ∀ i η, ((univ.filter fun x : Ξ => bad i (Function.update η i x)).card : ℝ) ≤
      ε * Fintype.card Ξ) :
    ((univ.filter fun ξ : Fin B → Ξ => ∃ i, bad i ξ).card : ℝ) ≤
      B * ε * (Fintype.card Ξ : ℝ) ^ B := by
  classical
  have hpos : (0 : ℝ) < Fintype.card Ξ := by exact_mod_cast Fintype.card_pos
  have hrow : ∀ i, ((univ.filter fun ξ : Fin B → Ξ => bad i ξ).card : ℝ) ≤
      ε * (Fintype.card Ξ : ℝ) ^ B := by
    intro i
    have h1 := card_mul_eq_sum (fun ξ : Fin B → Ξ => bad i ξ) i
    have h2 : (((univ.filter fun ξ : Fin B → Ξ => bad i ξ).card * Fintype.card Ξ : ℕ) : ℝ) ≤
        (Fintype.card Ξ : ℝ) ^ B * (ε * Fintype.card Ξ) := by
      rw [h1]
      push_cast
      calc _ ≤ ∑ _η : Fin B → Ξ, ε * (Fintype.card Ξ : ℝ) := sum_le_sum fun η _ => h i η
        _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
    push_cast at h2
    nlinarith
  calc ((univ.filter fun ξ : Fin B → Ξ => ∃ i, bad i ξ).card : ℝ)
      ≤ ∑ i : Fin B, ((univ.filter fun ξ : Fin B → Ξ => bad i ξ).card : ℝ) := by
        have : (univ.filter fun ξ : Fin B → Ξ => ∃ i, bad i ξ) ⊆
            univ.biUnion fun i : Fin B => univ.filter fun ξ : Fin B → Ξ => bad i ξ := by
          intro ξ hξ
          simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hξ ⊢
          exact hξ
        exact_mod_cast (card_le_card this).trans card_biUnion_le
    _ ≤ ∑ _i : Fin B, ε * (Fintype.card Ξ : ℝ) ^ B := sum_le_sum fun i _ => hrow i
    _ = B * ε * (Fintype.card Ξ : ℝ) ^ B := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end DenseMcsp
