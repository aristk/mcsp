/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBatch

/-!
# One table of masked lookups shared by all rows
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler
open scoped Classical

variable {B v m k n t r c : ℕ} {A : Wires n}

def block (v a : ℕ) (b : Bits v) (z : ℕ) : Bool :=
  if h : a ≤ z ∧ z < a+v then b ⟨z-a,by omega⟩ else false

def padded (data : Fin m → Fin k → Bool) (i : Fin k) (z : ℕ) :=
  if hz : z < m then data ⟨z,hz⟩ i else false

def rowBlock (v : ℕ) (data : Fin m → Fin k → Bool) (i : Fin k) (j : Fin B) : Bits v :=
  fun l ↦ padded data i (j.val*v+l.val)

/-- At most one group contributes, including for the last, zero-padded group. -/
theorem row_blocks (hv : 0 < v) (hm : m ≤ B*v) (data : Fin m → Fin k → Bool)
    (i : Fin k) (z : ℕ) :
    (∃ j : Fin B, block v (j.val*v) (rowBlock v data i j) z = true) ↔
      padded data i z = true := by
  constructor
  · rintro ⟨j,hj⟩
    unfold block at hj
    split at hj
    · rename_i h
      simpa only [rowBlock,Nat.add_sub_of_le h.1] using hj
    · contradiction
  · intro hz
    have hz' : z < m := by
      by_contra h
      simp [padded,h] at hz
    let j : Fin B := ⟨z / v,(Nat.div_lt_iff_lt_mul hv).mpr (hz'.trans_le hm)⟩
    have hr : j.val*v ≤ z ∧ z < j.val*v+v :=
      ⟨Nat.div_mul_le_self z v,by
        rw [← Nat.succ_mul]
        exact (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self _)⟩
    exact ⟨j,by simpa only [block,dite_eq_left hr,rowBlock,Nat.add_sub_of_le hr.1] using hz⟩

/-- Computing one predicate for every group and every possible data
pattern is affordable. A row is then a balanced OR of existing wires. -/
theorem Bank.read_all (hc : Bank A c) (z : Bits n → ℕ)
    (data : Fin m → Fin k → Bool) (hv : 0 < v) (hm : m ≤ B*v)
    (htr : t ≤ r) (hb : B ≤ 2^(r-t+1))
    (hf : ∀ a (b : Bits v), Ready (fun g ↦ (g,0) ∈ A) (fun x ↦ block v a b (z x)) (t+6)) :
    Bank (family (fun i x ↦ padded data i (z x)) (r+7) ∪ A)
      (c + B*2^v*2^(t+6) + k*(B-1)) := by
  let L : Fin B × Bits v → Table n := fun p x ↦ block v (p.1.val*v) p.2 (z x)
  let A' := family L (t+6) ∪ A
  have ha : Bank A' (c + B*2^v*2^(t+6)) := by
    simpa [Bits,A'] using hc.many L (fun p ↦ (hf (p.1.val*v) p.2).make)
  have read_one (i : Fin k) :
      Make A' (fun x ↦ padded data i (z x)) (r+7) (B-1) := by
    let U := fun j : Fin B ↦ L (j,rowBlock v data i j)
    have hu (j : Fin B) : Make A' (U j) (t+6) 0 :=
      Make.input (Or.inl (mem_family L (t+6) (j,rowBlock v data i j)))
    have hh := Make.any_of_card (l := r-t+1) U (by simpa using hb) hu
    refine (hh.mono (by omega) (by simp)).congr ?_
    intro x
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact row_blocks hv hm data i (z x)
  have ht := ha.many _ read_one
  rw [Fintype.card_fin] at ht
  exact ht.weaken (Set.union_subset_union_right _ Set.subset_union_right) le_rfl

end SuperlinearMcsp.Shallow
