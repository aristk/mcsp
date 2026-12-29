/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Reorder
import DenseMcsp.ExposeTree
import DenseMcsp.Affine

set_option linter.unusedSectionVars false

/-!
# Cancelling repeated leaves (second part of `expose`)

A leaf that occurs twice in a tree cancels. For a list of leaf occurrences there is a list
without repetitions, made of leaves of the original list, with the same sum of labels.
-/

namespace DenseMcsp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Removing an element of a repetition-free list subtracts its label. -/
theorem lsum_erase (lab : ℕ → Form ι) (X : ι → Bool) {R : List ℕ} (hR : R.Nodup) {z : ℕ}
    (hz : z ∈ R) :
    lsum lab X R = xor ((lab z).bit X) (lsum lab X (R.erase z)) := by
  induction R with
  | nil => exact absurd hz (by simp)
  | cons a R ih =>
    by_cases haz : a = z
    · subst haz
      simp [lsum]
    · have hz' : z ∈ R := by
        rcases List.mem_cons.1 hz with h | h
        · exact absurd h.symm haz
        · exact h
      have hR' : R.Nodup := (List.nodup_cons.1 hR).2
      rw [List.erase_cons_tail (by simpa using haz)]
      have := ih hR' hz'
      show xor ((lab a).bit X) (lsum lab X R) = _
      show _ = xor ((lab z).bit X) (xor ((lab a).bit X) (lsum lab X (R.erase z)))
      rw [this]
      cases (lab a).bit X <;> cases (lab z).bit X <;> cases lsum lab X (R.erase z) <;> rfl

/-- A list of leaf occurrences has the same sum as the repetition-free list of the leaves that
occur an odd number of times. -/
theorem exists_reduced (lab : ℕ → Form ι) (L : List ℕ) :
    ∃ R : List ℕ, R.Nodup ∧ (∀ z, z ∈ R ↔ ¬ Even (L.count z)) ∧
      ∀ X, lsum lab X R = lsum lab X L := by
  induction L with
  | nil => exact ⟨[], List.nodup_nil, by simp, fun X => rfl⟩
  | cons a L ih =>
    obtain ⟨R, hnd, hpar, hsum⟩ := ih
    by_cases ha : a ∈ R
    · have hodd : ¬ Even (L.count a) := (hpar a).1 ha
      refine ⟨R.erase a, hnd.erase a, fun z => ?_, fun X => ?_⟩
      · by_cases hza : z = a
        · subst hza
          simp only [List.count_cons_self]
          constructor
          · intro h
            exact absurd h (hnd.not_mem_erase)
          · intro h
            exact absurd (by simpa [Nat.even_add_one] using hodd) h
        · rw [List.mem_erase_of_ne hza, hpar z, List.count_cons_of_ne (Ne.symm hza)]
      · have h1 := lsum_erase lab X hnd ha
        have h2 : lsum lab X (a :: L) = xor ((lab a).bit X) (lsum lab X L) := rfl
        rw [h2, ← hsum X, h1]
        cases (lab a).bit X <;> cases lsum lab X (R.erase a) <;> rfl
    · have heven : Even (L.count a) := by
        by_contra h
        exact ha ((hpar a).2 h)
      refine ⟨a :: R, List.nodup_cons.2 ⟨ha, hnd⟩, fun z => ?_, fun X => ?_⟩
      · by_cases hza : z = a
        · subst hza
          simp only [List.mem_cons, true_or, List.count_cons_self, true_iff]
          rw [Nat.even_add_one]
          exact not_not.2 heven
        · rw [List.mem_cons, List.count_cons_of_ne (Ne.symm hza), hpar z]
          simp [hza]
      · show xor ((lab a).bit X) (lsum lab X R) = xor ((lab a).bit X) (lsum lab X L)
        rw [hsum X]

/-- Every element of the reduced list occurs in the original one. -/
theorem reduced_mem {R L : List ℕ} {z : ℕ} (h : ∀ z, z ∈ R ↔ ¬ Even (L.count z)) (hz : z ∈ R) :
    z ∈ L := by
  have := (h z).1 hz
  by_contra hn
  exact this (by simp [List.count_eq_zero_of_not_mem hn])

/-- The reduced list is no longer than the original one. -/
theorem reduced_length_le {R L : List ℕ} (hR : R.Nodup)
    (h : ∀ z, z ∈ R ↔ ¬ Even (L.count z)) : R.length ≤ L.length := by
  have h1 : R.length = R.toFinset.card := (List.toFinset_card_of_nodup hR).symm
  have h2 : R.toFinset ⊆ L.toFinset := fun z hz => by
    simpa using reduced_mem h (by simpa using hz)
  have h3 := Finset.card_le_card h2
  have h4 := List.toFinset_card_le L
  omega

end DenseMcsp
