/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Collected
import SuperlinearMcsp.SignedRepair
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Checking a subset of equalities by a single partial matching

The collector is any deterministic compactor satisfying the paper's specification.
Each request carries its own index, and each table row carries the return address.
The blank tags are prefix counts in the actual order of the compacted array.
-/

noncomputable section

namespace SuperlinearMcsp.DirectMatching

open Finset LookupRows SignedRepair
open scoped Classical

variable {m q b : ℕ} {V L : Type*}

def blanks (r : Places m q) := univ.filter (fun j ↦ r j = none)

def rank (r : Places m q) (j : Fin q) := ((blanks r).filter (· < j)).card

theorem mem_blanks (r : Places m q) (j : Fin q) : j ∈ blanks r ↔ r j = none := by
  simp [blanks]

theorem rank_mono {r : Places m q} {j k : Fin q} (hj : r j = none) (h : j < k) :
    rank r j < rank r k := by
  apply card_lt_card
  constructor
  · intro l hl
    obtain ⟨hl, hl'⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hl, lt_trans hl' h⟩
  · intro hn
    have hh := hn (mem_filter.mpr ⟨(mem_blanks r j).mpr hj, h⟩)
    exact lt_irrefl j (mem_filter.mp hh).2

theorem rank_inj (r : Places m q) : Set.InjOn (rank r) ↑(blanks r) := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((rank_mono ((mem_blanks r i).mp hi) hij).ne h).elim
  · exact hij
  · exact ((rank_mono ((mem_blanks r j).mp hj) hij).ne h.symm).elim

theorem rank_range (r : Places m q) :
    (blanks r).image (rank r) = range (blanks r).card := by
  apply eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    refine mem_range.mpr (card_lt_card ⟨filter_subset _ _, ?_⟩)
    intro hr
    exact lt_irrefl j (mem_filter.mp (hr hj)).2
  · rw [card_range, card_image_of_injOn (rank_inj r)]

variable {p : Collector m q} {s : Finset (Fin m)}

theorem blank_count (hp : Collects b p) (hs : s.card ≤ b) :
    (blanks (p s)).card + s.card = q := by
  have hn : (univ.filter fun j ↦ ¬ p s j = none).card = s.card := by
    symm
    apply card_bij (fun i hi ↦ ((hp.covers s hs i).mpr hi).choose)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, by rw [((hp.covers s hs i).mpr hi).choose_spec]; simp⟩
    · intro i hi j hj he
      have h := ((hp.covers s hs i).mpr hi).choose_spec
      rw [he, ((hp.covers s hs j).mpr hj).choose_spec] at h
      exact (Option.some.inj h).symm
    · intro j hj
      cases h : p s j with
      | none => exact ((mem_filter.mp hj).2 h).elim
      | some i =>
        have hi := (hp.covers s hs i).mp ⟨j, h⟩
        exact ⟨i, hi, hp.once s hs _ j i ((hp.covers s hs i).mpr hi).choose_spec h⟩
  have h := card_filter_add_card_filter_not (s := univ) (fun j ↦ p s j = none)
  rw [hn, card_univ, Fintype.card_fin] at h
  exact h

def word (f : Fin m → L) (r : Places m q) (j : Fin q) : L ⊕ ℕ :=
  match r j with
  | none => .inr (rank r j)
  | some i => .inl (f i)

theorem word_injective (hp : Collects b p) (hs : s.card ≤ b) {f : Fin m → L}
    (hf : Function.Injective f) : Function.Injective (word f (p s)) := by
  intro j k he
  cases hj : p s j <;> cases hk : p s k <;> simp [word, hj, hk] at he
  · exact rank_inj (p s) ((mem_blanks _ _).mpr hj) ((mem_blanks _ _).mpr hk) he
  · rw [hf he] at hj
    exact hp.once s hs j k _ hj hk

def entryTag (a : Fin m → Fin m) (B : Fin m → V) (i : Fin m) := (i, a i, B i)

def requestTag (d : Fin m → Fin m) (C : Fin m → V) (i : Fin m) := (d i, i, C i)

def good (a d : Fin m → Fin m) (B C : Fin m → V) (i : Fin m) :=
  a (d i) = i ∧ B (d i) = C i

abbrev Guess (m q : ℕ) := Finset (Fin m) × Equiv.Perm (Fin q)

def accepts (b : ℕ) (p : Collector m q) (a d : Fin m → Fin m) (B C : Fin m → V)
    (s : Finset (Fin m)) (g : Guess m q) :=
  g.1.card ≤ b ∧ ∀ j,
    word (entryTag a B) (p g.1) (g.2 j) = word (requestTag d C) (p s) j

variable {a d : Fin m → Fin m} {B C : Fin m → V} {g : Guess m q}

theorem forced (hp : Collects b p) (hs : s.card ≤ b) (h : accepts b p a d B C s g) :
    (∀ i ∈ s, good a d B C i) ∧ g.1 = s.image d := by
  have req (i : Fin m) (hi : i ∈ s) : good a d B C i ∧ d i ∈ g.1 := by
    obtain ⟨j, hj⟩ := (hp.covers s hs i).mpr hi
    have hw := h.2 j
    cases ht : p g.1 (g.2 j) with
    | none => simp [word, ht, hj] at hw
    | some t =>
      simp [word, ht, hj, entryTag, requestTag] at hw
      obtain ⟨rfl', h₁, h₂⟩ := hw
      subst t
      exact ⟨⟨h₁, h₂⟩, (hp.covers _ h.1 _).mp ⟨_, ht⟩⟩
  refine ⟨fun i hi ↦ (req i hi).1, Subset.antisymm ?_ ?_⟩
  · intro t ht
    obtain ⟨k, hk⟩ := (hp.covers _ h.1 t).mpr ht
    obtain ⟨j, rfl⟩ := g.2.surjective k
    have hw := h.2 j
    cases hj : p s j with
    | none => simp [word, hk, hj] at hw
    | some i =>
      simp [word, hk, hj, entryTag, requestTag] at hw
      exact mem_image.mpr ⟨i, (hp.covers _ hs i).mp ⟨j, hj⟩, hw.1.symm⟩
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
    exact (req i hi).2

theorem unique (hp : Collects b p) (hs : s.card ≤ b) {g' : Guess m q}
    (h : accepts b p a d B C s g) (h' : accepts b p a d B C s g') : g = g' := by
  have eq := (forced hp hs h).2.trans (forced hp hs h').2.symm
  refine Prod.ext eq (Equiv.ext fun j ↦ ?_)
  apply word_injective hp h.1 (f := entryTag a B) (fun _ _ he ↦ congrArg Prod.fst he)
  rw [h.2, eq, h'.2]

theorem exists_match (hp : Collects b p) (hs : s.card ≤ b)
    (h : ∀ i ∈ s, good a d B C i) : ∃ g, accepts b p a d B C s g := by
  let t := s.image d
  have hc : t.card = s.card := by
    refine card_image_of_injOn ?_
    intro i hi j hj hij
    exact (h i hi).1.symm.trans ((congrArg a hij).trans (h j hj).1)
  have ht := hc.le.trans hs
  have cnt : (blanks (p s)).card = (blanks (p t)).card := by
    have cs := blank_count hp hs
    have ct := blank_count hp ht
    omega
  have occ (j : Fin q) : ∃ k,
      word (entryTag a B) (p t) k = word (requestTag d C) (p s) j := by
    cases hj : p s j with
    | none =>
      have hr : rank (p s) j ∈ (blanks (p t)).image (rank (p t)) := by
        rw [rank_range, ← cnt, ← rank_range]
        exact mem_image_of_mem _ ((mem_blanks _ _).mpr hj)
      obtain ⟨k, hk, hrk⟩ := mem_image.mp hr
      exact ⟨k, by simp [word, hj, (mem_blanks _ _).mp hk, hrk]⟩
    | some i =>
      have hi := (hp.covers s hs i).mp ⟨j, hj⟩
      obtain ⟨k, hk⟩ := (hp.covers t ht (d i)).mpr (mem_image_of_mem _ hi)
      exact ⟨k, by simp [word, hj, hk, entryTag, requestTag, (h i hi).1, (h i hi).2]⟩
  let f (j : Fin q) := (occ j).choose
  have hf : Function.Injective f := by
    intro j k he
    apply word_injective hp hs (f := requestTag d C) (fun _ _ h' ↦
      congrArg (fun z ↦ z.2.1) h')
    exact (occ j).choose_spec.symm.trans
      ((congrArg (word (entryTag a B) (p t)) he).trans (occ k).choose_spec)
  let e := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  exact ⟨(t, e), ht, fun j ↦ (occ j).choose_spec⟩

variable (R : Type*) [CommRing R]

/-- After checking the common permutation of all fields there is exactly one
witness on successful subsets and none otherwise. -/
theorem match_sum (hp : Collects b p) (hs : s.card ≤ b)
    (a d : Fin m → Fin m) (B C : Fin m → V) :
    (∑ g : Guess m q, if accepts b p a d B C s g then (1 : R) else 0) =
      if ∀ i ∈ s, good a d B C i then 1 else 0 := by
  by_cases h : ∀ i ∈ s, good a d B C i
  · obtain ⟨g, hg⟩ := exists_match hp hs h
    have hg' (g' : Guess m q) : accepts b p a d B C s g' ↔ g' = g :=
      ⟨fun h' ↦ unique hp hs h' hg, fun he ↦ he.symm ▸ hg⟩
    rw [ite_eq_left h]
    simp [hg']
  · have hn (g : Guess m q) : ¬ accepts b p a d B C s g :=
      fun ha ↦ h (forced hp hs ha).1
    simp [hn, h]

def errors (a d : Fin m → Fin m) (B C : Fin m → V) :=
  univ.filter (fun i ↦ ¬good a d B C i)

/-- The inner guess marks only successful equalities. A mark outside the
inner subset contributes the sign minus one, including over odd fields. -/
def inner (b : ℕ) (p : Collector m q) (a d : Fin m → Fin m) (B C : Fin m → V)
    (J : Finset (Fin m)) : R :=
  ∑ K ∈ J.powerset,
    (∑ g : Guess m q, if accepts b p a d B C K g then (1 : R) else 0) *
    (-1 : R) ^ (J \ K).card

theorem inner_eq (hp : Collects b p) (a d : Fin m → Fin m) (B C : Fin m → V)
    {J : Finset (Fin m)} (hJ : J.card ≤ b) :
    inner R b p a d B C J =
      if J ⊆ errors a d B C then (-1 : R)^J.card else 0 := by
  let c (i : Fin m) : R := if good a d B C i then 1 else 0
  have expand : inner R b p a d B C J = ∏ i ∈ J, (c i + (-1 : R)) := by
    rw [inner, prod_add]
    apply sum_congr rfl
    intro K hK
    rw [match_sum R hp ((card_le_card (mem_powerset.mp hK)).trans hJ)]
    simp [c, prod_ite_zero]
  rw [expand]
  by_cases h : J ⊆ errors a d B C
  · rw [ite_eq_left h, ← prod_const]
    apply prod_congr rfl
    intro i hi
    simp [c, (mem_filter.mp (h hi)).2]
  · rw [ite_eq_right h]
    obtain ⟨i, hi, he⟩ := not_subset.mp h
    have hgood : good a d B C i := by simpa [errors] using he
    exact prod_eq_zero hi (by simp [c, hgood])

/-- The sum implemented by a single direction of smaller routing calls. -/
theorem reduction (hp : Collects b p) (a d : Fin m → Fin m) (B C : Fin m → V) :
    (∑ J ∈ boundedMarkers (I := Fin m) b, inner R b p a d B C J) =
      markedFailureSum (R := R) b (errors a d B C) := by
  rw [markedFailureSum, sum_filter]
  exact sum_congr rfl fun _ hj ↦ inner_eq R hp a d B C (mem_filter.mp hj).2

theorem repair (hp : Collects b p) (a d : Fin m → Fin m) (B C : Fin m → V) (A : R)
    (perfect : errors a d B C = ∅ → A = 1)
    (support : b < (errors a d B C).card → A = 0) :
    A * (∑ J ∈ boundedMarkers (I := Fin m) b, inner R b p a d B C J) =
      if errors a d B C = ∅ then 1 else 0 := by
  rw [reduction R hp]
  exact weightedMarkedFailureSum_eq_indicator b _ A perfect support

end SuperlinearMcsp.DirectMatching
