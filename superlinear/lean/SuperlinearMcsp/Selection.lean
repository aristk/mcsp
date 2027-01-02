/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Router
import SuperlinearMcsp.Trigger

/-!
# Finite search and the remaining nonuniform choice

The executable function `sigmaDenominator` can change its answer at most
once. An empty prefix only certifies the absence of small tests in that
prefix. The stabilization theorem uses classical case analysis and gives
no numerical bound on the stage of the last change.
-/

namespace SuperlinearMcsp.Selection

open Enumeration Router Trigger

def cap (H : ℕ) := width H * 2 ^ allowance H

def Admissible (H : ℕ) :=
  2 ^ 50 ≤ H.log2 ∧ Feasible (inputs H) (cap H) (check H)

def test (H : ℕ) : Bool :=
  decide (2 ^ 50 ≤ H.log2) && search (inputs H) (cap H) (check H)

theorem test_iff (H : ℕ) : test H = true ↔ Admissible H := by
  rw [test, Bool.and_eq_true, decide_eq_true_eq, search_iff]
  rfl

/-- Least successful length among 0 through j, including j. -/
def first (j : ℕ) := (List.range (j + 1)).find? test

theorem none_iff (j : ℕ) :
    first j = none ↔ ∀ H, H ≤ j → ¬ Admissible H := by
  simp only [first, List.find?_eq_none, List.mem_range, Nat.lt_succ_iff, test_iff]

theorem some_iff {j H : ℕ} :
    first j = some H ↔ H ≤ j ∧ Admissible H ∧ ∀ i, i < H → ¬ Admissible i := by
  rw [first, List.find?_eq_some_iff_getElem]
  simp only [List.length_range, List.getElem_range, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, test_iff, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hok, i, hi, rfl, hmin⟩
    exact ⟨hi, hok, hmin⟩
  · rintro ⟨hj, hok, hmin⟩
    exact ⟨hok, H, hj, rfl, hmin⟩

theorem frozen {i j H : ℕ} (h : first i = some H) (hj : i ≤ j) :
    first j = some H := by
  obtain ⟨hi, ho, hm⟩ := some_iff.mp h
  exact some_iff.mpr ⟨hi.trans hj, ho, hm⟩

/-- A witnessed routing test is enough to find a least one by a bounded search. -/
theorem witness {H : ℕ} (h : Admissible H) :
    ∃ k, first H = some k ∧ k ≤ H ∧ ∀ j, k ≤ j → first j = some k := by
  cases hs : first H with
  | none => exact ((none_iff H).mp hs H le_rfl h).elim
  | some k =>
    obtain ⟨hk, ho, hm⟩ := some_iff.mp hs
    exact ⟨k, rfl, hk, fun _ hj ↦ some_iff.mpr ⟨hj, ho, hm⟩⟩

def sigmaDenominator (j : ℕ) : ℕ :=
  match first j with
  | none => 2 ^ 44
  | some k => 8 * denominator k

theorem positive (j : ℕ) : 0 < sigmaDenominator j := by
  unfold sigmaDenominator
  cases h : first j with
  | none => decide
  | some k =>
    have hk : 2 ^ 50 ≤ k.log2 := (some_iff.mp h).2.1.1
    have := Nat.log2_le_self k
    change 0 < 8 * (2 ^ 24 * k)
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by omega))

/-- An admissible test makes the denominator strictly larger, so the
candidate exponent can only decrease. -/
theorem first_decrease {j H : ℕ} (h : first j = some H) :
    2 ^ 44 < sigmaDenominator j := by
  have hh : 2 ^ 50 ≤ H.log2 := (some_iff.mp h).2.1.1
  have := Nat.log2_le_self H
  rw [sigmaDenominator, h]
  change 2 ^ 44 < 8 * (2 ^ 24 * H)
  omega

theorem monotone : Monotone sigmaDenominator := by
  intro i j hij
  cases hi : first i with
  | some H => rw [sigmaDenominator, sigmaDenominator, hi, frozen hi hij]
  | none =>
    have he : sigmaDenominator i = 2 ^ 44 := by rw [sigmaDenominator, hi]
    rw [he]
    cases hj : first j with
    | none => rw [sigmaDenominator, hj]
    | some H => exact (first_decrease hj).le

/-- After any strict change, every later answer is identical. -/
theorem one_change {i j : ℕ} (hij : i ≤ j)
    (h : sigmaDenominator i ≠ sigmaDenominator j) (k : ℕ) (hk : j ≤ k) :
    sigmaDenominator k = sigmaDenominator j := by
  unfold sigmaDenominator at *
  cases hj : first j with
  | none =>
    have hi := (none_iff i).mpr (fun H hH ↦ (none_iff j).mp hj H (hH.trans hij))
    rw [hi, hj] at h
    exact (h rfl).elim
  | some v => rw [frozen hj hk]

/-- The non-effective step is precisely the split on whether some length passes. -/
theorem stabilizes :
    ∃ q N : ℕ, 0 < q ∧ (∀ j, N ≤ j → sigmaDenominator j = q) ∧
      ((q = 2 ^ 44 ∧ ∀ H, ¬ Admissible H) ∨
       ∃ H, Admissible H ∧ (∀ i, i < H → ¬ Admissible i) ∧ q = 2 ^ 27 * H) := by
  by_cases hx : ∃ H, Admissible H
  · obtain ⟨H, h⟩ := hx
    obtain ⟨k, hfirst, _, hfixed⟩ := witness h
    obtain ⟨_, ho, hm⟩ := some_iff.mp hfirst
    refine ⟨sigmaDenominator k, k, positive k, ?_, Or.inr ⟨k, ho, hm, ?_⟩⟩
    · intro j hj
      rw [sigmaDenominator, hfixed j hj, sigmaDenominator, hfixed k le_rfl]
    · rw [sigmaDenominator, hfixed k le_rfl]
      simp only [denominator]
      omega
  · have no : ∀ H, ¬ Admissible H := fun H h ↦ hx ⟨H, h⟩
    refine ⟨2 ^ 44, 0, by decide, ?_, Or.inl ⟨rfl, no⟩⟩
    intro j _
    rw [sigmaDenominator, (none_iff j).mpr (fun H _ ↦ no H)]

end SuperlinearMcsp.Selection
