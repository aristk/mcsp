/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Dependent random choice with bad triples deleted

All sums count ordered samples with replacement. A triple may repeat
a vertex. Deleting its first coordinate removes all offending triples.
The selected family is contained in the neighborhood of one sampled point.
-/

noncomputable section

namespace SuperlinearMcsp.Neighbors

open Finset
open scoped Classical

variable {A B : Type*} [Fintype A] [Fintype B] {n : ℕ}

abbrev Triple (A : Type*) := A × A × A

def keeps (s : Finset B) (f : Fin n → B) : Prop := ∀ j, f j ∈ s

theorem samples (s : Finset B) (n : ℕ) :
    (univ.filter (keeps (n := n) s)).card = s.card ^ n := by
  rw [← Fintype.card_piFinset_const]
  congr 1
  ext f
  simp [keeps]

def kept (s : A → Finset B) (f : Fin n → B) : Finset A :=
  univ.filter fun i ↦ keeps (s i) f

theorem sum_kept (s : A → Finset B) (n : ℕ) :
    (∑ f : Fin n → B, (kept s f).card) = ∑ i, (s i).card ^ n := by
  simp only [kept, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← samples, card_filter]

def common (s : A → Finset B) (t : Triple A) :=
  s t.1 ∩ s t.2.1 ∩ s t.2.2

omit [Fintype A] [Fintype B] in
theorem members {s : A → Finset B} {x y z : A} {b : B}
    (h : b ∈ common s (x,y,z)) : (b ∈ s x ∧ b ∈ s y) ∧ b ∈ s z :=
  ⟨mem_inter.mp (mem_inter.mp h).1, (mem_inter.mp h).2⟩

omit [Fintype A] [Fintype B] in
theorem keeps_common (s : A → Finset B) (x y z : A) (f : Fin n → B) :
    keeps (common s (x, y, z)) f ↔ keeps (s x) f ∧ keeps (s y) f ∧ keeps (s z) f := by
  simp only [keeps, common, mem_inter, forall_and, and_assoc]

def weak (s : A → Finset B) (D : ℕ) : Finset (Triple A) :=
  univ.filter fun t ↦ D * (common s t).card < Fintype.card B

def bad (s : A → Finset B) (D : ℕ) (f : Fin n → B) :=
  (weak s D).filter (fun t ↦ keeps (common s t) f)

theorem sum_bad (s : A → Finset B) (n D : ℕ) :
    (∑ f : Fin n → B, (bad s D f).card) = ∑ t ∈ weak s D, (common s t).card ^ n := by
  simp only [bad, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← samples, card_filter]

theorem few_bad (s : A → Finset B) (n D : ℕ) (h : Fintype.card A ^ 3 ≤ D ^ n)
    (hd : 0 < D) : (∑ f : Fin n → B, (bad s D f).card) ≤ Fintype.card B ^ n := by
  rw [sum_bad]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hd : 0 < D ^ n)
  rw [mul_sum]
  have hw : (weak s D).card ≤ D ^ n := by
    refine (card_le_univ _).trans ?_
    rw [show Fintype.card (Triple A) = Fintype.card A ^ 3 by
      simp only [Triple, Fintype.card_prod]; ring]
    exact h
  calc
    _ ≤ ∑ _t ∈ weak s D, Fintype.card B ^ n := by
      apply sum_le_sum
      intro t ht
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (mem_filter.mp ht).2.le _
    _ ≤ _ := by
      rw [sum_const, Nat.nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ hw

theorem many_kept (s : A → Finset B) {m L : ℕ} (hm : 0 < Fintype.card A)
    (hL : 0 < L)
    (hd : Fintype.card A * Fintype.card B ≤ L * ∑ i, (s i).card)
    (h : m * L ^ (n + 1) ≤ Fintype.card A) :
    m * Fintype.card B ^ (n + 1) ≤ ∑ f : Fin (n + 1) → B, (kept s f).card := by
  rw [sum_kept]
  have hc := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun i ↦ (s i).card)
    (fun _ _ ↦ Nat.zero_le _) n
  rw [card_univ, Nat.cast_id] at hc
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos hL : 0 < L ^ (n + 1))
    (Nat.pow_pos hm : 0 < Fintype.card A ^ n))
  calc
    _ = Fintype.card A ^ n * (m * L ^ (n + 1)) * Fintype.card B ^ (n + 1) := by ring
    _ ≤ Fintype.card A ^ n * Fintype.card A * Fintype.card B ^ (n + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = (Fintype.card A * Fintype.card B) ^ (n + 1) := by rw [mul_pow, pow_succ (Fintype.card A)]
    _ ≤ (L * ∑ i, (s i).card) ^ (n + 1) := Nat.pow_le_pow_left hd _
    _ ≤ _ := by
      rw [mul_pow, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hc

def clean (s : A → Finset B) (D : ℕ) (f : Fin n → B) :=
  kept s f \ (bad s D f).image Prod.fst

theorem good (s : A → Finset B) (D : ℕ) {f : Fin n → B} {x y z : A}
    (hx : x ∈ clean s D f) (hy : y ∈ clean s D f) (hz : z ∈ clean s D f) :
    Fintype.card B ≤ D * (common s (x,y,z)).card := by
  by_contra! h
  have hall : keeps (common s (x,y,z)) f := (keeps_common ..).mpr
    ⟨(mem_filter.mp (mem_sdiff.mp hx).1).2, (mem_filter.mp (mem_sdiff.mp hy).1).2,
      (mem_filter.mp (mem_sdiff.mp hz).1).2⟩
  have hw : (x,y,z) ∈ weak s D := mem_filter.mpr ⟨mem_univ _, h⟩
  exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y,z), mem_filter.mpr ⟨hw, hall⟩, rfl⟩)

theorem choose [Nonempty A] [Nonempty B] (s : A → Finset B) {m L D : ℕ}
    (hL : 0 < L) (hD : 0 < D)
    (hd : Fintype.card A * Fintype.card B ≤ L * ∑ i, (s i).card)
    (h : (m + 1) * L ^ (n + 1) ≤ Fintype.card A)
    (hb : Fintype.card A ^ 3 ≤ D ^ (n + 1)) :
    ∃ (T : Finset A) (b : B), m ≤ T.card ∧ (∀ i ∈ T, b ∈ s i) ∧
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, Fintype.card B ≤ D * (common s (x,y,z)).card := by
  have hk := many_kept s Fintype.card_pos hL hd h
  have hf := few_bad s _ _ hb hD
  have hex : ∃ f : Fin (n + 1) → B, m + (bad s D f).card ≤ (kept s f).card := by
    by_contra! hno
    have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun f _ ↦ hno f)
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_pi_const] at hlt
    rw [add_mul, one_mul, Nat.mul_comm m] at hk
    omega
  obtain ⟨f, he⟩ := hex
  refine ⟨clean s D f, f 0, ?_, ?_, fun _ hx _ hy _ hz ↦ good s D hx hy hz⟩
  · have hh := card_image_le (s := bad s D f) (f := Prod.fst)
    have hd' := le_card_sdiff ((bad s D f).image Prod.fst) (kept s f)
    unfold clean
    omega
  · intro i hi
    exact (mem_filter.mp (mem_sdiff.mp hi).1).2 0

end SuperlinearMcsp.Neighbors
