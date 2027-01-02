/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ConcreteProbe
import SuperlinearMcsp.SingleBatch
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# From unrestricted address maps to one routing test

A guessed pair of maps need not be inverse. The routing test forces that
condition in addition to the four field equalities. This file connects
the sum over all maps to the sum over permutations in DirectMatching,
and packs sixteen such instances into a single test.
-/

noncomputable section

namespace SuperlinearMcsp.RoutedFields

open DirectMatching LookupRows SingleBatch Finset
open scoped Classical

variable {m q b : ℕ} {W : Type}

abbrev Payload (W : Type) := W × W × W
abbrev Tag (m : ℕ) := Bool × Fin m × Fin m
abbrev Row (m : ℕ) (W : Type) := Fin m × Fin m × Payload W
abbrev Raw (m q : ℕ) := Finset (Fin m) × (Fin q → Fin q) × (Fin q → Fin q)

def index (small : q < m) (r : Places m q) (j : Fin q) : Fin m :=
  ⟨rank r j, lt_of_le_of_lt (by
    unfold rank
    simpa using card_le_univ ((blanks r).filter (· < j))) small⟩

variable [Zero W]

def column (small : q < m) (pack : Tag m ↪ W) (f : Fin m → Row m W)
    (r : Places m q) (j : Fin q) : Fin 4 → W :=
  match r j with
  | none => ![pack (false, index small r j, ⟨0, by omega⟩), 0, 0, 0]
  | some i => ![pack (true, (f i).1, (f i).2.1),
      (f i).2.2.1, (f i).2.2.2.1, (f i).2.2.2.2]

theorem same (small : q < m) (pack : Tag m ↪ W) (f g : Fin m → Row m W)
    (r t : Places m q) (j k : Fin q) :
    (∀ i, column small pack f r j i = column small pack g t k i) ↔
      word f r j = word g t k := by
  cases hj : r j <;> cases hk : t k <;>
    simp [column, word, hj, hk, Fin.forall_fin_succ, Prod.ext_iff, Fin.ext_iff, index,
      and_assoc]

structure Job (m : ℕ) (W : Type) where
  a : Fin m → Fin m
  d : Fin m → Fin m
  B : Fin m → Payload W
  C : Fin m → Payload W
  s : Finset (Fin m)

variable (small : q < m) (pack : Tag m ↪ W) (p : Collector m q)

def table (z : Job m W) (g : Raw m q) (i : Fin 4) (j : Fin q) :=
  column small pack (entryTag z.a z.B) (p g.1) j i

def wanted (z : Job m W) (i : Fin 4) (j : Fin q) :=
  column small pack (requestTag z.d z.C) (p z.s) j i

def checked (b : ℕ) (z : Job m W) (g : Raw m q) :=
  g.1.card ≤ b ∧ ∀ i, routed g.2.1 g.2.2 (table small pack p z g i) (wanted small pack p z i)

def both (g : Guess m q) : Raw m q := (g.1, g.2.symm, g.2)

theorem both_inj : Function.Injective (both (m := m) (q := q)) := by
  intro g h he
  exact Prod.ext (congrArg (fun z : Raw m q ↦ z.1) he) (Equiv.ext (congrFun (congrArg (fun z : Raw m q ↦ z.2.2) he)))

theorem checked_iff (z : Job m W) (g : Guess m q) :
    checked small pack p b z (both g) ↔ accepts b p z.a z.d z.B z.C z.s g := by
  refine and_congr_right (fun _ ↦ ⟨?_, ?_⟩)
  · intro h j
    apply (same small pack _ _ _ _ _ _).mp
    exact fun i ↦ (h i j).2
  · intro h i j
    exact ⟨g.2.symm_apply_apply j, (same small pack _ _ _ _ _ _).mpr (h j) i⟩

theorem determined {z : Job m W} {v : Raw m q} (hv : checked small pack p b z v) :
    ∃ g : Guess m q, both g = v := by
  have inv : Function.LeftInverse v.2.1 v.2.2 := fun j ↦ (hv.2 0 j).1
  let e := Equiv.ofBijective v.2.2 ⟨inv.injective, Finite.surjective_of_injective inv.injective⟩
  refine ⟨(v.1, e), Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) rfl)⟩
  change e.symm j = v.2.1 j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact (e.symm_apply_apply i).trans (inv i).symm

variable (R : Type) [CommRing R]

theorem raw_sum (z : Job m W) :
    (∑ v : Raw m q, if checked small pack p b z v then (1 : R) else 0) =
    ∑ g : Guess m q, if accepts b p z.a z.d z.B z.C z.s g then (1 : R) else 0 := by
  symm
  rw [← sum_filter, ← sum_filter]
  refine sum_bij (fun g _ ↦ both g) ?_ (fun _ _ _ _ he ↦ both_inj he) ?_ (by simp)
  · intro g hg
    exact mem_filter.mpr ⟨mem_univ _, (checked_iff small pack p z g).mpr (mem_filter.mp hg).2⟩
  · intro v hv
    obtain ⟨g, rfl⟩ := determined small pack p (mem_filter.mp hv).2
    exact ⟨g, mem_filter.mpr ⟨mem_univ _, (checked_iff small pack p z g).mp
      (mem_filter.mp hv).2⟩, rfl⟩

/-- Exactly one call, with the six-bit prefix preserved in both maps.
The admissibility check on the subsets of table rows is local. -/
def packed (b : ℕ) (z : Fin 16 → Job m W) (v : Fin 16 → Raw m q) :=
  (∀ i, (v i).1.card ≤ b) ∧
  routed (fun j : Block × Fin q ↦ (j.1, (v j.1.1).2.1 j.2))
    (fun j ↦ (j.1, (v j.1.1).2.2 j.2))
    (fun j ↦ table small pack p (z j.1.1) (v j.1.1) j.1.2 j.2)
    (fun j ↦ wanted small pack p (z j.1.1) j.1.2 j.2)

theorem packed_iff (z : Fin 16 → Job m W) (v : Fin 16 → Raw m q) :
    packed small pack p b z v ↔ ∀ i, checked small pack p b (z i) (v i) := by
  unfold packed
  rw [combine (fun i ↦ (v i.1).2.1) (fun i ↦ (v i.1).2.2)
    (fun i ↦ table small pack p (z i.1) (v i.1) i.2)
    (fun i ↦ wanted small pack p (z i.1) i.2)]
  exact ⟨fun h i ↦ ⟨h.1 i, fun j ↦ h.2 (i,j)⟩,
    fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i.1).2 i.2⟩⟩

/-- Summing over the unconstrained maps of all sixteen jobs gives exactly
the product of the sixteen sums in DirectMatching.inner. -/
theorem packed_sum (z : Fin 16 → Job m W) :
    (∑ v : Fin 16 → Raw m q, if packed small pack p b z v then (1 : R) else 0) =
    ∏ i, ∑ g : Guess m q, if accepts b p (z i).a (z i).d (z i).B (z i).C (z i).s g
      then (1 : R) else 0 := by
  simp_rw [← raw_sum small pack p R (b := b)]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro v _
  simp [packed_iff, prod_ite_zero]

theorem sixteen (hp : Collects b p) (z : Fin 16 → Job m W) (hs : ∀ i, (z i).s.card ≤ b) :
    (∑ v : Fin 16 → Raw m q, if packed small pack p b z v then (1 : R) else 0) =
    if ∀ i, ∀ j ∈ (z i).s, good (z i).a (z i).d (z i).B (z i).C j then 1 else 0 := by
  rw [packed_sum]
  conv_lhs =>
    enter [2, i]
    rw [match_sum R hp (hs i)]
  simp [prod_ite_zero]

def bitIndex : Bool ≃ Fin 2 where
  toFun x := if x then 1 else 0
  invFun x := x == 1
  left_inv := by decide
  right_inv := by decide

/-- Concatenation of the real-entry flag and the two addresses. -/
def tagIndex (m : ℕ) : Tag m ≃ Fin (2 * (m * m)) :=
  (Equiv.prodCongr bitIndex finProdFinEquiv).trans finProdFinEquiv

theorem tag_width (h : ℕ) :
    2 * (ConcreteProbe.tables h * ConcreteProbe.tables h) = 2^(2*h+3) := by
  unfold ConcreteProbe.tables
  rw [← two_mul, ← pow_succ', ← pow_add, ← pow_succ', show h+1+(h+1)+1 = 2*h+3 by omega]

def label {h w : ℕ} (hw : 2*h + 3 ≤ w) :
    Tag (ConcreteProbe.tables h) ↪ Disagreements.Binary (Fin w) :=
  (tagIndex (ConcreteProbe.tables h)).toEmbedding.trans
    (Records.address (2 * (ConcreteProbe.tables h * ConcreteProbe.tables h)) w (by
      rw [tag_width]
      exact Nat.pow_le_pow_right (by decide) hw))

end SuperlinearMcsp.RoutedFields
