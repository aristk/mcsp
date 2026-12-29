/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Research.Circuits.MultiLookup

set_option linter.unusedSectionVars false

/-!
# A lookup bank with the paper's cost

Arist Kojevnikov adapted `Research.MultiLookup.allBits` and `Research.LookupBank.Store.bulk`
from James W. E. Kavanagh's *Randomized Circuit Lower Bounds for Dense MCSP*, v1.0.0
(copyright 2026 James W. E. Kavanagh, Apache 2.0, see NOTICE).

The original subset banks cost `g·2^l·l`. Here `Store.bulk_sets` builds a set of signals per
group. In `allBits'` each of `g+1` groups gets all `2^l` subset ORs with one gate each
(`Store.words`). Combining the `g+1` selected signals of a row takes `g` gates (`Store.disjoin`),
as in equation (eq:bank) of the paper.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank Research.MultiLookup
open scoped Classical

variable {n a b g l : ℕ} {A : Set (Table n)} {k : ℕ}

/-- Add several families of tables, family `i` costing `c` gates once the earlier ones exist. -/
theorem Store.bulk_sets {I : Type} [Fintype I] (h : Store A k) (S : I → Set (Table n)) (c : ℕ)
    (one : ∀ i B j, A ⊆ B → Store B j → Store (S i ∪ B) (j + c)) :
    Store ((⋃ i, S i) ∪ A) (k + Fintype.card I * c) := by
  suffices ∀ s : Finset I, Store ((⋃ i ∈ s, S i) ∪ A) (k + s.card * c) by
    simpa only [Finset.mem_univ, Set.iUnion_true, Finset.card_univ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    have := one i _ _ (fun x hx => Or.inr hx) ih
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul, ← add_assoc]
    refine this.keep ?_ (le_refl _)
    rintro y (hy | hy)
    · simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert] at hy ⊢
      obtain ⟨j, hj, hyj⟩ := hy
      rcases hj with rfl | hj
      · exact Or.inl hyj
      · exact Or.inr (Or.inl ⟨j, hj, hyj⟩)
    · exact Or.inr (Or.inr hy)

variable {J : Type} [Fintype J]

/-- All output columns of a two-field lookup, with the paper's cost. -/
theorem allBits' (h : Store A k) (H : Fin a → Table n) (L : Fin b → Table n)
    (hh : ∀ i, H i ∈ A) (hl : ∀ i, L i ∈ A)
    (room : 2^b ≤ (g+1)*l) (data : J → Bits a → Bits b → Bool) :
    Store (Set.range (fun j x => data j (fun i => H i x) (fun i => L i x)) ∪ A)
      (k + (2*2^a + 2*2^b + (g+1)*2^l + Fintype.card J * (2^a*(g+1) + 2^a))) := by
  obtain ⟨embed⟩ : Nonempty (Bits b ↪ Fin (g+1) × Fin l) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Bits] using room)
  let low := Function.invFun embed
  have onto (x : Bits b) : low (embed x) = x := Function.leftInverse_invFun embed.injective x
  have high := h.decoder H hh
  have both := high.decoder L (fun i => Or.inr (hl i))
  let u : Fin (g+1) → Fin l → Table n := fun i z => test L (low (i,z))
  have hu : ∀ i z, u i z ∈ (Set.range (test L) ∪ (Set.range (test H) ∪ A)) :=
    fun i z => Or.inl ⟨_, rfl⟩
  have built := Store.bulk_sets both (fun i : Fin (g+1) => Set.range (word (u i))) (2^l)
    (by
      intro i B j sub hb
      exact hb.words (u i) (fun z => sub (hu i z)))
  let line := fun (j : J) (a' : Bits a) (i : Fin (g+1)) =>
    word (u i) (fun z => data j a' (low (i,z)))
  let row := fun (j : J) (a' : Bits a) (x : Bits n) => test H a' x && disj (line j a') x
  have all := built.bulk (fun j => anyBit (row j)) (2^a*(g+1)+2^a) (by
    intro j B w sub hb
    have rows := hb.bulk (row j) (g+1) (by
      intro v C c more hc
      have col := hc.disjoin (line j v) (fun i => more (sub (Or.inl (Set.mem_iUnion.mpr ⟨i, ⟨_, rfl⟩⟩))))
      have out := col.gate (f := test H v) (g := disj (line j v)) (· && ·)
        (Or.inr (more (sub (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))))) (Set.mem_insert _ _)
      refine out.keep ?_ (by omega)
      rintro y (rfl | hy)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))
    have out := join rows (row j) (fun v => Or.inl ⟨v,rfl⟩)
    simp only [Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at out
    exact out.keep (fun _ hx => hx.imp_right Or.inr) (by omega))
  have correct (j : J) : anyBit (row j) =
      fun x => data j (fun i => H i x) (fun i => L i x) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [anyBit, row, line, disj, word, u, test, Bool.and_eq_true, decide_eq_true_eq,
      true_and]
    constructor
    · rintro ⟨a', rfl, i, z, hz, hLx⟩
      have : (fun t => L t x) = low (i, z) := hLx
      rw [this]
      exact hz
    · intro yes
      let v := embed (fun i => L i x)
      refine ⟨_, rfl, v.1, v.2, ?_, ?_⟩
      · have e : low (v.1, v.2) = fun i => L i x := onto _
        rw [e]; exact yes
      · have e : low (v.1, v.2) = fun i => L i x := onto _
        rw [e]
  apply all.keep
  · rintro f (⟨j,rfl⟩|hf)
    · exact Or.inl ⟨j,correct j⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr hf)))
  · simp only [Fintype.card_fin]
    omega

end DenseMcsp
