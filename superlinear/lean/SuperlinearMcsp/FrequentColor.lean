/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Disagreements
import SuperlinearMcsp.PermGraph
import Mathlib.Logic.Equiv.Fintype

/-!
# A color with few exceptions

For a coloring of the bit positions of one word, all colors except
a most frequent one occupy at most half the positions. Each change of
color is charged at its source, so no change is counted twice.
-/

noncomputable section

namespace SuperlinearMcsp.Disagreements

open Finset
open scoped Classical

variable {W K : Type*} [Fintype W] [DecidableEq W] [Fintype K] [DecidableEq K]

def color (f : W → K) (c : K) := univ.filter (fun i ↦ f i = c)

omit [Fintype K] [DecidableEq W] in
theorem colored {i : W} {f : W → K} {c : K} : i ∈ color f c ↔ f i = c := by simp [color]

omit [DecidableEq W] in
theorem exceptions (f : W → K) (c : K) :
    dist f (fun _ ↦ c) = ∑ k, if k = c then 0 else (color f k).card := by
  have he (k : K) :
      (if k = c then 0 else (color f k).card) =
        ∑ i, if f i = k then bit k c else 0 := by
    by_cases h : k = c
    · simp [h]
    · simp only [color, card_filter, ite_eq_right h, bit_of_ne h]
  simp only [he]
  rw [sum_comm]
  simp [dist]

theorem changes (f : W → K) (p : Equiv.Perm W) :
    (∑ k, ((color f k).filter (fun i ↦ p i ∉ color f k)).card) =
      dist (f ∘ p) f := by
  have he (k : K) :
      ((color f k).filter (fun i ↦ p i ∉ color f k)).card =
        ∑ i, if f i = k then bit (f (p i)) k else 0 := by
    rw [color, card_filter, sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : f (p i) = k <;> simp [h, bit_of_ne]
  simp only [he]
  rw [sum_comm]
  simp [dist]

theorem frequent [Nonempty K] {τ : Fin 48 → Equiv.Perm W} (h : Flow.Spreads τ) (f : W → K) :
    ∃ c : K, dist f (fun _ ↦ c) ≤ 10 * ∑ j, dist (f ∘ τ j) f := by
  obtain ⟨c, _, hc⟩ := exists_max_image univ (fun k ↦ (color f k).card) univ_nonempty
  refine ⟨c, ?_⟩
  rw [exceptions]
  simp only [← changes f]
  rw [sum_comm (f := fun j k ↦ ((color f k).filter fun i ↦ τ j i ∉ color f k).card),
    mul_sum]
  apply sum_le_sum
  intro k hk
  by_cases he : k = c
  · rw [ite_eq_left he]
    exact Nat.zero_le _
  rw [ite_eq_right he]
  apply h
  have hd : Disjoint (color f k) (color f c) := by
    exact disjoint_left.mpr fun _ h₁ h₂ ↦ he ((colored.mp h₁).symm.trans (colored.mp h₂))
  have hs := card_le_univ (color f k ∪ color f c)
  rw [card_union_of_disjoint hd] at hs
  have := hc k hk
  omega

end SuperlinearMcsp.Disagreements
