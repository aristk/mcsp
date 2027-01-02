/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.OddEven

/-!
# Correctness of the odd-even sorter

The selected initial segment at every cutoff has the same size as
for Mathlib's tuple sort. This also proves the whole-record permutation
property, including when many keys agree.
-/

namespace SuperlinearMcsp.OddEven

open Finset

variable {α : Type*} [LinearOrder α] {h : ℕ}

def halves (h : ℕ) : Fin (2^h) ⊕ Fin (2^h) ≃ Fin (2^(h+1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ,Nat.mul_two]))

def low (i : Fin (2^h)) := halves h (.inl i)
def high (i : Fin (2^h)) := halves h (.inr i)

def sort : (h : ℕ) → Line h α → Line h α
  | 0, x => x
  | k+1, x => merge k (sort k (x ∘ low)) (sort k (x ∘ high))

def count (x : Line h α) (a : α) := #{i | x i ≤ a}

theorem count_le (x : Line h α) (a : α) : count x a ≤ 2^h :=
  (card_filter_le _ _).trans_eq (by simp)

theorem count_split (x : Line (h+1) α) (a : α) :
    count x a = count (x ∘ low) a + count (x ∘ high) a := by
  let f := fun j ↦ if x j ≤ a then 1 else 0
  have he := (Equiv.sum_comp (halves h) f).symm
  rw [Fintype.sum_sum_type] at he
  simp only [count,card_filter]
  exact he

theorem sort_cut (h : ℕ) (x : Line h α) (a : α) : Cut (sort h x) a (count x a) := by
  induction h with
  | zero =>
    intro i
    have hu : i = 0 := Subsingleton.elim (α := Fin 1) i _
    by_cases h : x 0 ≤ a <;> simp [hu,sort,count,h,card_filter, -sum_boole]
  | succ h ih =>
    rw [count_split,sort]
    exact merge_cut h a _ _ _ _ (count_le ..) (count_le ..) (ih _) (ih _)

theorem count_perm (x : Line h α) (a : α) (σ : Equiv.Perm (Fin (2^h))) :
    count (x ∘ σ) a = count x a := by
  simp only [count,card_filter]
  exact Equiv.sum_comp σ (fun i ↦ if x i ≤ a then (1 : ℕ) else 0)

theorem sort_eq (h : ℕ) (x : Line h α) : sort h x = x ∘ Tuple.sort x := by
  funext j
  have hcut (a : α) : sort h x j ≤ a ↔ (x ∘ Tuple.sort x) j ≤ a := by
    rw [sort_cut h x a j, ← count_perm x a (Tuple.sort x)]
    exact Tuple.lt_card_le_iff_apply_le_of_monotone (Tuple.monotone_sort x)
  exact le_antisymm ((hcut _).mpr le_rfl) ((hcut _).mp le_rfl)

theorem perm (h : ℕ) (x : Line h α) : (List.ofFn (sort h x)).Perm (List.ofFn x) := by
  rw [sort_eq]
  exact (Tuple.sort x).ofFn_comp_perm x

end SuperlinearMcsp.OddEven
