/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.NeighborScale
import SuperlinearMcsp.XorMasks

/-!
# A single dense family controls every tested mask

The inputs are the triples selected in Section 3 and their splice tests.
An edge fixes three members of the relation. Its projection retains
the left string of each of the first two members and the right string
of the last member. The family on the left has distinct first strings.
-/

noncomputable section

namespace SuperlinearMcsp.Splice

open Finset Neighbors
open scoped Classical

variable {A : Type*} [Fintype A] [DecidableEq A]
  {S : Finset (Pair A)} {s : S → Finset (S × S)}
  {M : Pair A → Cube A → Cube A → Prop}

structure Triples (S : Finset (Pair A)) (s : S → Finset (S × S))
    (M : Pair A → Cube A → Cube A → Prop) : Prop where
  identify : ∀ a b, b ∈ s a → ∀ c d, d ∈ s c →
    a.val.1 = c.val.1 → b.1.val.1 = d.1.val.1 → b.2.val.2 = d.2.val.2 → a = c ∧ b = d
  plus : ∀ a b, b ∈ s a → b.1.val + b.2.val ∈ S
  test : ∀ a b, b ∈ s a → ∀ x y, M a.val x y →
    splice (support x) (support y) b.1.val b.2.val ∈ S ∧
    splice (support x) (support y) b.2.val b.1.val ∈ S

def generated (M : Pair A → Cube A → Cube A → Prop) (F : Finset S) (x y : Cube A) :=
  ∃ a ∈ F, M a.val x y

abbrev Shared (s : S → Finset (S × S)) (a b c : S) := ↥(common s (a,b,c))

abbrev firstOf {F : Finset (S × S)} (x : F) := x.val.1.val
abbrev secondOf {F : Finset (S × S)} (x : F) := x.val.2.val

theorem Triples.sample (h : Triples S s M) (a b c : S) :
    Sample S (fun x : Shared s a b c ↦ firstOf x) secondOf := by
  have adj (x : Shared s a b c) : x.val ∈ s a := (members x.property).1.1
  refine ⟨fun x ↦ x.val.1.property, fun x ↦ x.val.2.property,
    fun x ↦ h.plus a x.val (adj x), ?_⟩
  intro x y he he'
  exact Subtype.ext (h.identify _ _ (adj x) _ _ (adj y) rfl he he').2

theorem Triples.tests (h : Triples S s M) {a b c p : S} {x y : Cube A}
    (adj : ∀ i : Shared s a b c, i.val ∈ s p) (hm : M p.val x y) :
    Tests S (fun t : Shared s a b c ↦ firstOf t) secondOf (support x) (support y) :=
  ⟨fun i ↦ (h.test p _ (adj i) _ _ hm).1, fun i ↦ (h.test p _ (adj i) _ _ hm).2⟩

theorem Triples.compare (h : Triples S s M) {a b c : S} {x x' y y' z z' : Cube A}
    (hx : M a.val x x') (hy : M b.val y y') (hz : M c.val z z')
    {d e : ℕ} (hsize : space A * space A ≤ 2 ^ d * (common s (a,b,c)).card)
    (hs : S.card ≤ space A * 2 ^ e) (hde : 13 + 9 * e ≤ d) :
    Close (support x ∪ support y ∪ support z).card
      (support x' ∪ support y' ∪ support z').card (9 * d) := by
  let B : Fin 3 → Finset A := ![support x, support y, support z]
  let C : Fin 3 → Finset A := ![support x', support y', support z']
  have ht (i : Fin 3) : Tests S (fun t : Shared s a b c ↦ firstOf t) secondOf (B i) (C i) := by
    fin_cases i
    · exact h.tests (fun t ↦ (members t.property).1.1) hx
    · exact h.tests (fun t ↦ (members t.property).1.2) hy
    · exact h.tests (fun t ↦ (members t.property).2) hz
  have hc : space A * space A ≤ 2 ^ d * Fintype.card (Shared s a b c) := by
    rw [Fintype.card_coe]
    exact hsize
  simpa only [B, C, combined_three, Close] using union_bound (h.sample a b c) ht hc hs hde

set_option exponentiation.threshold 300

/-- The selected first vertices have edges in the original sample, even
if the hypotheses on their first strings are only known for nonempty rows. -/
theorem Triples.dense (h : Triples S s M) (ht : 2 ^ 264 ≤ Fintype.card A)
    (lo : space A ≤ S.card) (hi : S.card ≤ space A * 2 ^ allowance (Fintype.card A))
    (he : space A ^ 3 ≤ (2 ^ allowance (Fintype.card A)) ^ 10 * ∑ a, (s a).card) :
    ∃ F : Finset S, 2 ^ (Fintype.card A - fine (Fintype.card A)) ≤ F.card ∧
      (∀ a ∈ F, (s a).Nonempty) ∧ Set.InjOn (fun a : S ↦ a.val.1) ↑F ∧
      Unions (generated M F) (loss (Fintype.card A)) := by
  have lo' : 2 ^ Fintype.card A ≤ Fintype.card S := by rw [Fintype.card_coe]; exact lo
  have hi' : Fintype.card S ≤ 2 ^ Fintype.card A * 2 ^ allowance (Fintype.card A) := by
    rw [Fintype.card_coe]
    exact hi
  obtain ⟨F, b, hf, hall, hr⟩ := family _ ht lo' hi' s he
  refine ⟨F, hf, fun a ha ↦ ⟨b, hall a ha⟩, ?_, ?_⟩
  · intro a ha c hc he'
    exact (h.identify _ _ (hall a ha) _ _ (hall c hc) he' rfl rfl).1
  · rintro x x' y y' z z' ⟨a, ha, hx⟩ ⟨b', hb, hy⟩ ⟨c, hc, hz⟩
    exact h.compare hx hy hz (hr a ha b' hb c hc) hi (slack ht)

end SuperlinearMcsp.Splice
