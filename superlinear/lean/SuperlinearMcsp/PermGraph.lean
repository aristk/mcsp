/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Coarea
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

/-!
# The oriented multigraph of a family of permutations

Each directed edge keeps its own index. Parallel edges and fixed points in
different permutations contribute their actual multiplicities.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

variable {V : Type*}

def permGraph (τ : Fin 48 → Equiv.Perm V) : Graph V (Fin 48 × V) :=
  ⟨Prod.snd, fun e ↦ τ e.1 e.2⟩

variable [Fintype V] [DecidableEq V]

def Spreads (τ : Fin 48 → Equiv.Perm V) :=
  ∀ s : Finset V, 2 * s.card ≤ Fintype.card V →
    s.card ≤ 10 * ∑ j, (s.filter fun i ↦ τ j i ∉ s).card

theorem crossing (τ : Fin 48 → Equiv.Perm V) (j : Fin 48) (s : Finset V) :
    ((s.filter fun i ↦ τ j i ∉ s).card : ℝ) ≤
      ∑ i, |grad (permGraph τ) (flag s) (j, i)| := by
  let t := s.filter fun i ↦ τ j i ∉ s
  have he (i : V) (hi : i ∈ t) : |grad (permGraph τ) (flag s) (j, i)| = 1 := by
    obtain ⟨h, h'⟩ := mem_filter.mp hi
    simp [grad, flag, permGraph, h, h']
  have heq : (∑ i ∈ t, |grad (permGraph τ) (flag s) (j, i)|) = (t.card : ℝ) := by
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one]
  rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ abs_nonneg _)

theorem expands_of_perms {τ : Fin 48 → Equiv.Perm V} (h : Spreads τ) :
    Expands (permGraph τ) := by
  constructor
  · intro s hs
    rw [Fintype.sum_prod_type]
    have hn : (s.card : ℝ) ≤ 10 * ∑ j, ((s.filter fun i ↦ τ j i ∉ s).card : ℝ) := by
      exact_mod_cast h s hs
    exact hn.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ ↦ crossing τ j s)) (by norm_num))
  · intro x _
    rw [Fintype.sum_prod_type]
    have he (j : Fin 48) :
        (∑ i : V, (x i + x (τ j i))) = (∑ i, x i) + (∑ i, x i) := by
      rw [sum_add_distrib, Equiv.sum_comp (τ j) x]
    simp only [permGraph, he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    linarith

end SuperlinearMcsp.Flow
