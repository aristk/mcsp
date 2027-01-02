/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingBatch

/-!
# A single local row for the four-list test
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open Finset Subcalls Splice Disagreements LookupRows
open Records (Input Prescribed)
open RoutedFields (Raw Tag Job)
open scoped Classical

variable {X K W R : Type} {m q b : ℕ}

abbrev Selection (m q : ℕ) :=
  Finset (Fin m) × Finset (Fin m) × Raw m q

abbrev Choice (X : Type) (m q : ℕ) := Prescribed X × Selection m q

def legal (b : ℕ) (u : Selection m q) :=
  u.1.card ≤ b ∧ u.2.1 ⊆ u.1 ∧ u.2.2.1.card ≤ b

structure Layer (X K W : Type) (m q : ℕ) where
  e : X ≃ K × W
  idx : Bool × K ≃ Fin m
  short : q < m
  tag : Tag m ↪ Binary W
  collect : Collector m q
  τ : Fin 48 → Equiv.Perm W
  code : TaggedProbe.Encoder K W
  fixed : Prescribed X

namespace Layer

variable (s : Layer X K W m q) (c : BatchRows.Instance K W) (u : Choice X m q)

def input := BatchRows.input s.e c
def lists (s : Layer X K W m q) (u : Choice X m q) := DirectEvaluation.fill s.fixed u.1

def job : Job m (Binary W) where
  a := DirectEvaluation.req s.idx c.p c.a
  d := DirectEvaluation.req s.idx c.a c.p
  B := DirectEvaluation.rows s.idx s.e (s.input c) (s.lists u)
  C := DirectEvaluation.wanted s.idx s.e (s.input c) (s.lists u)
  s := u.2.2.1

def fields (i : Fin 4) : BatchRows.Instance (Fin q) W :=
  ⟨u.2.2.2.2.1,u.2.2.2.2.2,
    RoutedFields.table s.short s.tag s.collect (s.job c u) u.2.2.2 i,
    RoutedFields.wanted s.short s.tag s.collect (s.job c u) i⟩

section Score

variable [Fintype K] [Fintype X] [DecidableEq X] [CommRing R] (F : Pair X → R)

def weight :=
  DirectEvaluation.weight F s.e s.τ s.code (s.input c) (s.lists u)

def row : Row K (Binary W) (Fin q) (Choice X m q) R where
  fields := s.fields
  factor c u :=
    if legal (Fintype.card K / 2^20) u.2 then
      s.weight c u F * (-1)^(u.2.1 \ u.2.2.1).card
    else 0

theorem term (y : Prescribed X) (J I : Finset (Fin m)) (v : Raw m q) :
    (s.row F).term c (y,J,I,v) =
    if J.card ≤ Fintype.card K / 2^20 then
      if I ⊆ J then
        DirectEvaluation.weight F s.e s.τ s.code (s.input c) (DirectEvaluation.fill s.fixed y) *
          ((if RoutedFields.checked s.short s.tag s.collect (Fintype.card K / 2^20)
            (s.job c (y,J,I,v)) v then 1 else 0) * (-1)^(J \ I).card)
      else 0
    else 0 := by
  have he : RoutedFields.checked s.short s.tag s.collect (Fintype.card K / 2^20)
      (s.job c (y,J,I,v)) v ↔ v.1.card ≤ Fintype.card K / 2^20 ∧
        BundleOK (s.fields c (y,J,I,v)) := Iff.rfl
  simp only [Row.term, row, legal, weight, lists, he]
  by_cases hb : BundleOK (s.fields c (y,J,I,v)) <;>
    simp [hb]
  split_ifs <;> grind

theorem inner (y : Prescribed X) (J I : Finset (Fin m)) :
    (∑ v : Raw m q, (s.row F).term c (y,J,I,v)) =
    if J.card ≤ Fintype.card K / 2^20 then
      if I ⊆ J then
        DirectEvaluation.weight F s.e s.τ s.code (s.input c) (DirectEvaluation.fill s.fixed y) *
        ((∑ g : DirectMatching.Guess m q, if DirectMatching.accepts
           (Fintype.card K / 2^20) s.collect
           (DirectEvaluation.req s.idx c.p c.a) (DirectEvaluation.req s.idx c.a c.p)
           (DirectEvaluation.rows s.idx s.e (s.input c) (DirectEvaluation.fill s.fixed y))
           (DirectEvaluation.wanted s.idx s.e (s.input c) (DirectEvaluation.fill s.fixed y)) I g
           then 1 else 0) * (-1)^(J \ I).card)
      else 0
    else 0 := by
  let z : Job m (Binary W) := ⟨DirectEvaluation.req s.idx c.p c.a,
    DirectEvaluation.req s.idx c.a c.p,
    DirectEvaluation.rows s.idx s.e (s.input c) (DirectEvaluation.fill s.fixed y),
    DirectEvaluation.wanted s.idx s.e (s.input c) (DirectEvaluation.fill s.fixed y),I⟩
  have he (v : Raw m q) : s.job c (y,J,I,v) = z := rfl
  simp_rw [s.term c F y J I, he]
  split
  · split
    · rw [← mul_sum, ← sum_mul, RoutedFields.raw_sum]
    · simp
  · simp

theorem sum_row :
    (∑ u, (s.row F).term c u) =
    DirectEvaluation.evaluate s.collect s.idx F s.e s.τ s.code s.fixed (s.input c) := by
  rw [Fintype.sum_prod_type, DirectEvaluation.evaluate]
  apply sum_congr rfl
  intro y _
  rw [Fintype.sum_prod_type,SignedRepair.boundedMarkers, mul_sum, sum_filter]
  apply sum_congr rfl
  intro J _
  rw [Fintype.sum_prod_type]
  simp_rw [s.inner c F y J]
  split
  · have hJ : J.powerset = univ.filter (fun I ↦ I ⊆ J) := by ext; simp
    rw [DirectMatching.inner, hJ, mul_sum, sum_filter]
    rfl
  · simp

end Score

def fixedAt (s : Layer X K W m q) : Fin 4 → Cube X :=
  ![s.fixed.1, s.fixed.2.1, s.fixed.2.2.1, s.fixed.2.2.2]

variable [Fintype K]

def extend (L : Finset (Binary W)) :=
  L ∪ univ.image (fun i : Fin 4 × K ↦ Records.split s.e (s.fixedAt i.1) i.2)

theorem extend_size (L : Finset (Binary W)) :
    (s.extend L).card ≤ L.card + 4 * Fintype.card K := by
  refine (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans ?_) _)
  rw [card_univ,Fintype.card_prod,Fintype.card_fin]

variable {L : Finset (Binary W)}

theorem fixed_mem (i : Fin 4) (j : K) :
    Records.split s.e (s.fixedAt i) j ∈ s.extend L :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ (i,j)))

theorem within (hz : 0 ∈ L) (htag : ∀ i, s.tag i ∈ L) (hc : Admissible L c) :
    Within (s.extend L) (s.fields c u) := by
  have keep : L ⊆ s.extend L := subset_union_left
  intro i j
  change RoutedFields.column _ _ (DirectMatching.entryTag _ _) (s.collect u.2.2.2.1) j i ∈ _
  unfold RoutedFields.column
  cases h : s.collect u.2.2.2.1 j with
  | none =>
    fin_cases i
    · exact keep (htag _)
    all_goals exact keep hz
  | some l =>
    obtain ⟨⟨d,k⟩,rfl⟩ := s.idx.surjective l
    cases d <;> fin_cases i
    · exact keep (htag _)
    · simpa [DirectMatching.entryTag,job,DirectEvaluation.rows] using keep hz
    · simpa [DirectMatching.entryTag,job,DirectEvaluation.rows,lists,DirectEvaluation.fill,fixedAt]
        using s.fixed_mem (L := L) 2 k
    · simpa [DirectMatching.entryTag,job,DirectEvaluation.rows,lists,DirectEvaluation.fill,fixedAt]
        using s.fixed_mem (L := L) 3 k
    · exact keep (htag _)
    · simpa [DirectMatching.entryTag,job,DirectEvaluation.rows,input,BatchRows.input] using keep (hc k)
    · simpa [DirectMatching.entryTag,job,DirectEvaluation.rows,lists,DirectEvaluation.fill,fixedAt]
        using s.fixed_mem (L := L) 0 k
    · simpa [DirectMatching.entryTag,job,DirectEvaluation.rows,lists,DirectEvaluation.fill,fixedAt]
        using s.fixed_mem (L := L) 1 k

end Layer
end SuperlinearMcsp.MatchingBatch
