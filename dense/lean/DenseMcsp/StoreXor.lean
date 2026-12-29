/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Research.Circuits.LookupBank
import DenseMcsp.XorCost
import DenseMcsp.Model

set_option linter.unusedSectionVars false

/-!
# XOR programs as circuits

`HasCost F c` means `F : 𝔽₂^a → 𝔽₂^N` is computed by an XOR program of `c` gates. Here the
programs are realized inside Kavanagh's `Store` (a set of available tables with a gate count):
given tables `t_j` in the store, the outputs of `F` on `(val (t_j x))_j` are obtained with `c`
more gates.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank

variable {n : ℕ} {A : Set (Table n)} {k : ℕ}

theorem val_xor (a b : Bool) : val (a ^^ b) = val a + val b := by
  cases a <;> cases b <;> decide

theorem val_false : val false = 0 := rfl

/-- A table realizing the formula `f` over the base tables `t`. -/
def Realizes {a : ℕ} (t : Fin a → Table n) (f : (Fin a → ZMod 2) → ZMod 2) (g : Table n) : Prop :=
  ∀ x, val (g x) = f (fun j => val (t j x))

theorem tree_store {a : ℕ} (t : Fin a → Table n) {f : (Fin a → ZMod 2) → ZMod 2} {c : ℕ}
    (hf : TreeCost (coordB a) f c) :
    ∀ (A : Set (Table n)) (k : ℕ), Store A k → (∀ j, t j ∈ A) →
      ∃ g : Table n, Realizes t f g ∧ Store (insert g A) (k + c) := by
  induction hf with
  | zero =>
    intro A k h _
    refine ⟨fun _ => false, fun x => rfl, ?_⟩
    exact h.constant false
  | base f hb =>
    intro A k h ht
    obtain ⟨i, rfl⟩ := hb
    exact ⟨t i, fun x => rfl, h.keep (Set.insert_subset (ht i) (Set.Subset.refl _)) (le_refl _)⟩
  | add f g c d hf hg ihf ihg =>
    intro A k h ht
    obtain ⟨gf, hgf, sf⟩ := ihf A k h ht
    obtain ⟨gg, hgg, sg⟩ := ihg (insert gf A) (k + c) sf (fun j => Set.mem_insert_of_mem _ (ht j))
    refine ⟨fun x => gf x ^^ gg x, fun x => ?_, ?_⟩
    · rw [val_xor, hgf x, hgg x]; rfl
    · have := sg.gate (f := gf) (g := gg) (fun a b => a ^^ b)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
      refine this.keep ?_ (by omega)
      intro y hy
      rcases hy with rfl | hy
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))

/-- Tables realizing all coordinates of a vector-valued map. -/
def RealizesV {a N : ℕ} (t : Fin a → Table n) (F : (Fin a → ZMod 2) → (Fin N → ZMod 2))
    (out : Fin N → Table n) : Prop :=
  ∀ i, Realizes t (fun v => F v i) (out i)

open Classical in
theorem direct_store {a N : ℕ} (E : (Fin a → ZMod 2) → (Fin N → ZMod 2)) (cs : Fin N → ℕ)
    (hE : ∀ i, TreeCost (coordB a) (fun x => E x i) (cs i)) (t : Fin a → Table n)
    (A : Set (Table n)) (k : ℕ) (h : Store A k) (ht : ∀ j, t j ∈ A) :
    ∃ out : Fin N → Table n, RealizesV t E out ∧ Store (Set.range out ∪ A) (k + ∑ i, cs i) := by
  have key : ∀ s : Finset (Fin N), ∃ out : Fin N → Table n,
      (∀ i ∈ s, Realizes t (fun v => E v i) (out i)) ∧
      Store (out '' (s : Set (Fin N)) ∪ A) (k + ∑ i ∈ s, cs i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ _ => false, by simp, by simpa using h⟩
    | @insert i s hi ih =>
      obtain ⟨out, hs, st⟩ := ih
      obtain ⟨g, hg, sg⟩ := tree_store t (hE i) (out '' (s : Set (Fin N)) ∪ A) _ st
        (fun j => Or.inr (ht j))
      refine ⟨Function.update out i g, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hg
        · have : j ≠ i := fun e => hi (e ▸ hj)
          simpa [Function.update_of_ne this] using hs j hj
      · rw [Finset.sum_insert hi]
        refine sg.keep ?_ (by omega)
        rintro y (⟨j, hj, rfl⟩ | hy)
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hj) with rfl | hj'
          · simp
          · have : j ≠ i := fun e => hi (e ▸ hj')
            simp only [Function.update_of_ne this]
            exact Set.mem_insert_of_mem _ (Or.inl ⟨j, Finset.mem_coe.mpr hj', rfl⟩)
        · exact Set.mem_insert_of_mem _ (Or.inr hy)
  obtain ⟨out, hs, st⟩ := key Finset.univ
  refine ⟨out, fun i => hs i (Finset.mem_univ _), ?_⟩
  simpa using st

theorem hascost_store {a N : ℕ} {F : (Fin a → ZMod 2) → (Fin N → ZMod 2)} {c : ℕ}
    (hF : HasCost F c) :
    ∀ (t : Fin a → Table n) (A : Set (Table n)) (k : ℕ), Store A k → (∀ j, t j ∈ A) →
      ∃ out : Fin N → Table n, RealizesV t F out ∧ Store (Set.range out ∪ A) (k + c) := by
  induction hF with
  | direct E cs hE =>
    intro t A k h ht
    exact direct_store E cs hE t A k h ht
  | comp hG hF ihG ihF =>
    intro t A k h ht
    obtain ⟨o1, r1, s1⟩ := ihG t A k h ht
    obtain ⟨o2, r2, s2⟩ := ihF o1 (Set.range o1 ∪ A) _ s1 (fun j => Or.inl ⟨j, rfl⟩)
    refine ⟨o2, fun i x => ?_, s2.keep ?_ (by omega)⟩
    · have hv : (fun j => val (o1 j x)) = _ := funext fun j => r1 j x
      rw [r2 i x, hv]; rfl
    · rintro y (hy | hy)
      · exact Or.inl hy
      · exact Or.inr (Or.inr hy)
  | append hH ih =>
    rename_i a m H c
    intro t A k h ht
    obtain ⟨o, r, s⟩ := ih t A k h ht
    refine ⟨Fin.append t o, fun i x => ?_, s.keep ?_ (le_refl _)⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right]
        exact r j x
    · rintro y (⟨i, rfl⟩ | hy)
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa [Fin.append_left] using Or.inr (ht j)
        · simp [Fin.append_right]
      · exact Or.inr hy
  | appendT hH ih =>
    rename_i a m H c
    intro t A k h ht
    obtain ⟨o, r, s⟩ := ih (fun j => t (Fin.natAdd a j)) A k h (fun j => ht _)
    let f : Fin a → Table n := fun i x => t (Fin.castAdd m i) x ^^ o i x
    have hb := s.bulk f 1 (fun i B j sub hb =>
      hb.gate (fun p q => p ^^ q) (sub (Or.inr (ht _))) (sub (Or.inl ⟨i, rfl⟩)))
    refine ⟨f, fun i x => ?_, hb.keep ?_ (by simp; omega)⟩
    · simp only [f, val_xor]
      rw [r i x]; rfl
    · rintro y (⟨i, rfl⟩ | hy)
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr (Or.inr hy)
  | weaken hH hle ih =>
    intro t A k h ht
    obtain ⟨out, r, s⟩ := ih t A k h ht
    exact ⟨out, r, s.keep (fun y hy => hy) (by omega)⟩

/-- `F` is computed by a circuit extension of `c` gates on top of any store holding its inputs. -/
def StoreCost {a N : ℕ} (F : (Fin a → ZMod 2) → (Fin N → ZMod 2)) (c : ℕ) : Prop :=
  ∀ (n : ℕ) (t : Fin a → Table n) (A : Set (Table n)) (k : ℕ), Store A k → (∀ j, t j ∈ A) →
    ∃ out : Fin N → Table n, RealizesV t F out ∧ Store (Set.range out ∪ A) (k + c)

theorem StoreCost.of_hasCost {a N : ℕ} {F : (Fin a → ZMod 2) → (Fin N → ZMod 2)} {c : ℕ}
    (h : HasCost F c) : StoreCost F c :=
  fun _ t A k hs ht => hascost_store h t A k hs ht

end DenseMcsp
