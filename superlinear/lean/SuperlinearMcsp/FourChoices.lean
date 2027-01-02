/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Neighbors
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Avoiding all four exceptional projections

The two right-hand choices use the transpose relation. A projection
contains three of the four prescribed strings. Recording the remaining
string makes each projection injective.
-/

noncomputable section

namespace SuperlinearMcsp.FourChoices

open Finset Neighbors
open scoped Classical

abbrev Quad (X : Type*) := X × X × X × X

variable {X A : Type*}

def split (q : Quad X) : Fin 4 → Triple X × X :=
  let a := q.1
  let b := q.2.1
  let c := q.2.2.1
  let d := q.2.2.2
  ![((a,b,c),d), ((b,a,c),d), ((c,d,a),b), ((d,c,a),b)]

def rebuild (x : Triple X × X) : Fin 4 → Quad X :=
  let a := x.1.1
  let b := x.1.2.1
  let c := x.1.2.2
  let d := x.2
  ![(a,b,c,d), (b,a,c,d), (c,d,a,b), (c,d,b,a)]

theorem recover (i : Fin 4) : Function.Injective (fun q : Quad X ↦ split q i) := by
  have inv : Function.LeftInverse (fun x ↦ rebuild x i) (fun q : Quad X ↦ split q i) := by
    intro q
    fin_cases i <;> rfl
  exact inv.injective

variable [Fintype X]

def blocked (i : Fin 4) (t : Finset (Triple X)) :=
  univ.filter (fun q : Quad X ↦ (split q i).1 ∈ t)

theorem mem_blocked {q : Quad X} {i : Fin 4} {t : Finset (Triple X)} :
    q ∈ blocked i t ↔ (split q i).1 ∈ t := by simp [blocked]

theorem blocked_size (i : Fin 4) (t : Finset (Triple X)) :
    (blocked i t).card ≤ t.card * Fintype.card X := by
  let f (q : blocked i t) : t × X :=
    (⟨(split q.val i).1, mem_blocked.mp q.property⟩, (split q.val i).2)
  have hi : Function.Injective f := by
    intro q r h
    apply Subtype.ext
    apply recover i
    have hh := Prod.mk.inj h
    exact Prod.ext (congrArg Subtype.val hh.1) hh.2
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective f hi

private theorem scale {D m z : ℕ} (hd : 2 ≤ D) (hm : 0 < m) (hz : z ≤ D ^ 8) :
    z * (4 * ((m ^ 3 - 1) * m)) < D ^ 10 * (m * (m * (m * m))) := by
  have hh : z * 4 ≤ D ^ 10 := by
    calc
      _ ≤ D ^ 8 * 2 ^ 2 := Nat.mul_le_mul_right _ hz
      _ ≤ D ^ 8 * D ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
      _ = _ := by rw [← pow_add]
  have hl : m ^ 3 - 1 < m ^ 3 := Nat.sub_lt (Nat.pow_pos hm) (by decide)
  rw [← mul_assoc, show m * (m * (m * m)) = m ^ 3 * m by ring]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hh)
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hl hm) (by positivity))

theorem avoid [Nonempty X] {D : ℕ} (hd : 2 ≤ D) (T : Finset A) (ht : T.card ≤ D ^ 8)
    (bad : A → Fin 4 → Finset (Triple X))
    (h : ∀ a ∈ T, ∀ i, D ^ 10 * (bad a i).card < Fintype.card X ^ 3) :
    ∃ q : Quad X, ∀ a ∈ T, ∀ i, (split q i).1 ∉ bad a i := by
  let E (a : A) (i : Fin 4) := blocked i (bad a i)
  let B (a : A) := univ.biUnion (E a)
  let m := Fintype.card X
  have he (a : A) (ha : a ∈ T) (i : Fin 4) :
      D ^ 10 * (E a i).card ≤ (m ^ 3 - 1) * m := by
    refine (Nat.mul_le_mul_left _ (blocked_size i (bad a i))).trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (h a ha i))
  have hb (a : A) (ha : a ∈ T) : D ^ 10 * (B a).card ≤ 4 * ((m ^ 3 - 1) * m) := by
    refine (Nat.mul_le_mul_left _ card_biUnion_le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (s := univ) (fun i _ ↦ he a ha i)).trans ?_
    simp
  have hc : D ^ 10 * (T.biUnion B).card < D ^ 10 * Fintype.card (Quad X) := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ card_biUnion_le) ?_
    rw [mul_sum]
    refine lt_of_le_of_lt (sum_le_sum hb) ?_
    rw [sum_const, Nat.nsmul_eq_mul]
    simp only [Quad, Fintype.card_prod]
    exact scale hd Fintype.card_pos ht
  obtain ⟨q, hq⟩ := sdiff_nonempty_of_card_lt_card
    (show (T.biUnion B).card < (univ : Finset (Quad X)).card by
      rw [card_univ]
      exact Nat.lt_of_mul_lt_mul_left hc)
  refine ⟨q, ?_⟩
  intro a ha i hi
  exact (mem_sdiff.mp hq).2 (mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr
    ⟨i, mem_univ _, mem_blocked.mpr hi⟩⟩)

end SuperlinearMcsp.FourChoices
