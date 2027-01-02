/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBank

/-!
# Building many wires and balanced disjunctions without padding gates
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2
open scoped Classical

variable {ι : Type} {n a c d l : ℕ} {A : Wires n}

theorem mem_family (f : ι → Table n) (d : ℕ) (i : ι) : (f i,d) ∈ family f d :=
  ⟨i,rfl⟩

theorem mem_pins (i : Fin n) : ((fun x ↦ x i),0) ∈ pins n := ⟨i,rfl⟩

/-- All outputs of the family are computed once and may be reused. -/
theorem Bank.many [Fintype ι] (hc : Bank A c) (f : ι → Table n)
    (hf : ∀ i, Make A (f i) d a) :
    Bank (family f d ∪ A) (c + Fintype.card ι * a) := by
  let V (s : Finset ι) := {y | ∃ i ∈ s, (f i,d) = y} ∪ A
  have aux (s : Finset ι) : Bank (V s) (c + s.card * a) := by
    induction s using Finset.induction_on with
    | empty => simpa [V] using hc
    | @insert i s hi ih =>
      have h := hf i (Set.subset_union_right (s := {y | ∃ j ∈ s, (f j,d) = y})) ih
      refine h.weaken ?_ (by rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]; omega)
      rintro y (⟨j,hj,rfl⟩|hy)
      · rcases Finset.mem_insert.mp hj with rfl|hs
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨j,hs,rfl⟩)
      · exact Set.mem_insert_of_mem _ (Or.inr hy)
  refine (aux Finset.univ).weaken ?_ (by simp)
  rintro y (⟨i,rfl⟩|hy)
  · exact Or.inl ⟨i,Finset.mem_univ _,rfl⟩
  · exact Or.inr hy

private theorem Ready.tree {f : Table n} (h : Ready (fun g ↦ (g,0) ∈ A) f d) :
    Make A f d (2^d - 1) := by
  induction h with
  | input h => exact Make.input h
  | const v => exact Make.const v
  | @gate op _ _ d _ _ ih₁ ih₂ =>
    exact (Make.gate op ih₁ ih₂).mono le_rfl (by
      have := Nat.two_pow_pos d
      rw [pow_succ]
      omega)
  | mono _ h ih => exact ih.mono h (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) h) _)

theorem Ready.make {f : Table n} (h : Ready (fun g ↦ (g,0) ∈ A) f d) :
    Make A f d (2^d) :=
  h.tree.mono le_rfl (Nat.sub_le _ _)

private theorem Make.or_finset (f : ι → Table n) (hf : ∀ i, Make A (f i) d a)
    (s : Finset ι) (hc : s.card ≤ 2^l) :
    Make A (fun x ↦ decide (∃ i ∈ s, f i x = true)) (d+l) (s.card*a + (s.card-1)) := by
  induction l generalizing s with
  | zero =>
    rw [pow_zero] at hc
    by_cases hz : s.card = 0
    · rw [Finset.card_eq_zero.mp hz]
      simpa using (Make.const (A := A) false).mono (Nat.zero_le d) le_rfl
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
      simpa using hf i
  | succ l ih =>
    by_cases hs : s.card ≤ 2^l
    · exact (ih s hs).mono (by omega) le_rfl
    obtain ⟨u,hu,he⟩ := Finset.exists_subset_card_eq (by omega : 2^l ≤ s.card)
    have hdiff := Finset.card_sdiff_of_subset hu
    rw [pow_succ] at hc
    have hu' := ih u he.le
    have hv' := ih (s \ u) (by omega)
    have hsum : u.card + (s \ u).card = s.card := by omega
    refine ((Make.gate (· || ·) hu' hv').mono (by omega) ?_).congr ?_
    · have hmul := congrArg (· * a) hsum
      rw [Nat.add_mul] at hmul
      have := Nat.two_pow_pos l
      omega
    · intro x
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_sdiff]
      constructor
      · rintro (⟨i,hi,ht⟩ | ⟨i,⟨hi,_⟩,ht⟩)
        · exact ⟨i,hu hi,ht⟩
        · exact ⟨i,hi,ht⟩
      · rintro ⟨i,hi,ht⟩
        by_cases hui : i ∈ u
        · exact Or.inl ⟨i,hui,ht⟩
        · exact Or.inr ⟨i,⟨hi,hui⟩,ht⟩

/-- Perform all the local computations and combine them, using exactly
one fewer OR gates than the number of inputs for a nonempty family. -/
theorem Make.any_of_card [Fintype ι] (f : ι → Table n) (hc : Fintype.card ι ≤ 2^l)
    (hf : ∀ i, Make A (f i) d a) :
    Make A (fun x ↦ decide (∃ i, f i x = true)) (d+l)
      (Fintype.card ι * a + (Fintype.card ι - 1)) := by
  simpa using Make.or_finset (l := l) f hf Finset.univ (by simpa using hc)

end SuperlinearMcsp.Shallow
