/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import SuperlinearMcsp.Stable

/-!
# Capacity of an intermediate run in the three-stage sorter

Global ranks are row-major. The records from one source that belong to a
given destination form an interval of local ranks. A fixed intermediate
block gets at most one residue class of that interval.
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open Finset

variable {r s : ℕ}

theorem one_residue (A P : Finset (Fin s))
    (hsub : P ⊆ A) (hint : ∀ i ∈ A, ∀ j ∈ A, Icc i j ⊆ A)
    (hmod : ∀ i ∈ P, ∀ j ∈ P, i.val % r = j.val % r) :
    r * P.card ≤ A.card + r := by
  by_cases hn : P.Nonempty
  · let a := P.min' hn
    let b := P.max' hn
    have ha : a ∈ P := P.min'_mem hn
    have hb : b ∈ P := P.max'_mem hn
    have hab := card_le_card (hint a (hsub ha) b (hsub hb))
    rw [Fin.card_Icc] at hab
    let q := fun i : Fin s ↦ i.val / r
    have hq : Set.InjOn q P := by
      intro i hi j hj he
      have h := hmod i hi j hj
      change i.val / r = j.val / r at he
      apply Fin.ext
      exact (Nat.div_add_mod i.val r).symm.trans (by rw [h,he,Nat.div_add_mod])
    have hset : P.image q ⊆ Icc (a.val / r) (b.val / r) := by
      intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr
        ⟨Nat.div_le_div_right (Fin.le_iff_val_le_val.mp (P.min'_le i hi)),
         Nat.div_le_div_right (Fin.le_iff_val_le_val.mp (P.le_max' i hi))⟩
    have hc := card_le_card hset
    rw [card_image_of_injOn hq, Nat.card_Icc] at hc
    refine (Nat.mul_le_mul_left r hc).trans ?_
    rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.mul_one]
    have hm := hmod a ha b hb
    have hab' : a.val ≤ b.val := P.min'_le b hb
    have had := Nat.div_add_mod a.val r
    have hbd := Nat.div_add_mod b.val r
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

abbrev Grid (r s : ℕ) := Fin r × Fin s

def rowPart (σ : Equiv.Perm (Grid r s)) (d i : Fin r) : Finset (Fin s) :=
  univ.filter (fun j ↦ (σ (i,j)).1 = d)

def runPart (σ : Equiv.Perm (Grid r s)) (mid : Grid r s → Fin r)
    (d h i : Fin r) : Finset (Fin s) :=
  (rowPart σ d i).filter (fun j ↦ mid (i,j) = h)

theorem destination_size (σ : Equiv.Perm (Grid r s)) (d : Fin r) :
    ∑ i, (rowPart σ d i).card = s := by
  let f : Grid r s → ℕ := fun x ↦ if x.1 = d then 1 else 0
  have he := Equiv.sum_comp σ f
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type f] at he
  simp only [rowPart, card_filter]
  refine he.trans ?_
  rw [Finset.sum_comm]
  simp [f, -Finset.sum_boole]

theorem capacity (σ : Equiv.Perm (Grid r s)) (mid : Grid r s → Fin r)
    (ordered : ∀ i, Monotone (fun j ↦ (σ (i,j)).1))
    (residue : ∀ i j k, mid (i,j) = mid (i,k) → j.val % r = k.val % r)
    (hsize : r*r ≤ s) (d h : Fin r) :
    ∑ i, (runPart σ mid d h i).card ≤ 2*s / r := by
  have hr : 0 < r := Nat.zero_lt_of_lt h.isLt
  have bound (i : Fin r) : r * (runPart σ mid d h i).card ≤ (rowPart σ d i).card + r := by
    refine one_residue _ _ (filter_subset _ _) ?_ ?_
    · intro a ha b hb j hj
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      have h₁ := ordered i (mem_Icc.mp hj).1
      have h₂ := ordered i (mem_Icc.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _, le_antisymm (h₂.trans_eq hb') (ha' ▸ h₁)⟩
    · intro j hj k hk
      exact residue i j k ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
  rw [Nat.le_div_iff_mul_le hr,Nat.mul_comm,Finset.mul_sum]
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ bound i)
  rw [Finset.sum_add_distrib, destination_size, Finset.sum_const,
      card_univ,Fintype.card_fin] at hc
  change _ ≤ s + r*r at hc
  omega

end SuperlinearMcsp.ThreeStage
