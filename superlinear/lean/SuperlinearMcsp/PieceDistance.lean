/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Coordinates
import SuperlinearMcsp.DenseMasks

/-!
# Bad labels cost many bit disagreements

A codeword consists of eight pieces. For each of five labels the same
piece number is selected in every word. One wrong label accounts for at
least w/4096 disagreements, even if several labels fail at that position.
-/

noncomputable section

namespace SuperlinearMcsp.Disagreements

open Finset
open scoped Classical

variable {X L K W : Type*}

abbrev Code (L W : Type*) := L → Fin 8 → Binary W
abbrev Labels (K L : Type*) := Fin 5 → K → L

def piece (e : X ≃ K × W) (code : Code L W) (x : K → L) (r : Fin 8) : Binary X :=
  fun i ↦ code (x (e i).1) r (e i).2

def agrees (p : K → K) (x y : Labels K L) (j : K) :=
  ∀ l, x l (p j) = y l j

variable [Fintype W]

def Separates (code : Code L W) :=
  ∀ u v, u ≠ v → Fintype.card W ≤ 2 ^ 12 * ∑ r, dist (code u r) (code v r)

variable [Fintype K]

def misses (p : K → K) (x y : Labels K L) := univ.filter (fun j ↦ ¬ agrees p x y j)

omit [Fintype K] in
theorem one_word {code : Code L W} (hc : Separates code)
    (p : K → K) (x y : Labels K L) (j : K) :
    (if ¬ agrees p x y j then 1 else 0) * Fintype.card W ≤
      2 ^ 12 * ∑ l, ∑ r, dist (code (x l (p j)) r) (code (y l j) r) := by
  by_cases h : ¬ agrees p x y j
  · rw [ite_eq_left h, one_mul]
    obtain ⟨l, hl⟩ := not_forall.mp h
    exact (hc _ _ hl).trans (Nat.mul_le_mul_left _
      (single_le_sum (f := fun l ↦ ∑ r, dist (code (x l (p j)) r) (code (y l j) r))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ l)))
  · rw [ite_eq_right h, zero_mul]
    exact Nat.zero_le _

variable [Fintype X]

theorem piece_weight (e : X ≃ K × W) (code : Code L W) (p : K → K)
    (x y : K → L) (r : Fin 8) :
    dist (piece e code x r ∘ outer e p) (piece e code y r) =
      ∑ j, dist (code (x (p j)) r) (code (y j) r) := by
  rw [← right_comp _ _ e.symm, dist_prod]
  simp only [piece, outer, pull, words, Function.comp_apply, Equiv.apply_symm_apply]

theorem counted {code : Code L W} (hc : Separates code)
    (e : X ≃ K × W) (p : K → K) (x y : Labels K L) :
    (misses p x y).card * Fintype.card W ≤
      2 ^ 12 * ∑ l, ∑ r, dist (piece e code (x l) r ∘ outer e p) (piece e code (y l) r) := by
  rw [misses, card_filter, sum_mul]
  refine (sum_le_sum (fun j _ ↦ one_word hc p x y j)).trans ?_
  simp only [piece_weight, ← mul_sum]
  rw [sum_comm (f := fun j l ↦ ∑ r, dist (code (x l (p j)) r) (code (y l j) r))]
  exact Nat.mul_le_mul_left _ (sum_le_sum fun _ _ ↦ (sum_comm ..).le)

theorem few [Nonempty K] [Nonempty W] {code : Code L W} (hc : Separates code)
    (e : X ≃ K × W) {p : K → K} {x y : Labels K L}
    (h : ∀ l r, (dist (piece e code (x l) r ∘ outer e p) (piece e code (y l) r) : ℝ) ≤
      2 ^ 42 * (Splice.delta * Fintype.card X)) :
    2 ^ 22 * (misses p x y).card < Fintype.card K := by
  have hh : ((misses p x y).card : ℝ) * Fintype.card W ≤
      2 ^ 12 * ∑ l, ∑ r, (dist (piece e code (x l) r ∘ outer e p)
        (piece e code (y l) r) : ℝ) := by exact_mod_cast counted hc e p x y
  have hm := sum_le_sum (s := univ) (fun l _ ↦ sum_le_sum (s := univ) (fun r _ ↦ h l r))
  rw [Fintype.card_congr e, Fintype.card_prod] at hm
  simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hm
  have hw : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have goal : (2 : ℝ) ^ 22 * (misses p x y).card < Fintype.card K := by
    apply lt_of_mul_lt_mul_right _ hw.le
    norm_num [Splice.delta] at hm
    linarith only [hm, hh, mul_pos hk hw]
  exact_mod_cast goal

end SuperlinearMcsp.Disagreements
