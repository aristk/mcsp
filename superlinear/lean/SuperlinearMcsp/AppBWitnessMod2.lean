/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Residues
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 2.2: Corollary 5 witness identity mod 2^r & Corollary 4 explicit parameters

This module implements the binomial witness count modulo $2^r$ in $\mathbb{F}_2$
and the exact layout identity for $c = 1/2$.
-/

namespace SuperlinearMcsp.AppB

/-- Choose modulo two power via `Residues.low_digits`. -/
theorem choose_mod_two_pow {A j r : ℕ} (hj : j < 2 ^ r) :
    (Nat.choose A j : ZMod 2) = (Nat.choose (A % 2 ^ r) j : ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Residues.low_digits (p := 2) hj

/-- Corollary 5 core binomial sum in $\mathbb{F}_2$. -/
theorem witness_mod_two_pow_sum (A : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (∑ j ∈ Finset.Ico 1 (2 ^ r), (Nat.choose A j : ZMod 2)) =
      if A % 2 ^ r ≠ 0 then 1 else 0 := by
  have h2r : 2 ≤ 2 ^ r := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hr) 2
  have hpos : 0 < 2 ^ r := Nat.lt_of_lt_of_le (by decide) h2r
  have hm_lt : A % 2 ^ r < 2 ^ r := Nat.mod_lt A hpos
  have h_congr : (∑ j ∈ Finset.Ico 1 (2 ^ r), (Nat.choose A j : ZMod 2)) =
      ∑ j ∈ Finset.Ico 1 (2 ^ r), (Nat.choose (A % 2 ^ r) j : ZMod 2) :=
    Finset.sum_congr rfl fun j hj ↦ choose_mod_two_pow (Finset.mem_Ico.mp hj).2
  rw [h_congr]
  generalize A % 2 ^ r = m at hm_lt ⊢
  by_cases hm : m = 0
  · subst hm
    simp only [ne_eq, not_true_eq_false, ite_false]
    apply Finset.sum_eq_zero
    intro j hj
    have h1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    rw [Nat.choose_eq_zero_of_lt h1]
    simp
  · simp only [hm, ne_eq, not_false_eq_true, ite_true]
    have hsum : (∑ j ∈ Finset.range (2 ^ r), (Nat.choose m j : ZMod 2)) = 0 := by
      have hsub : (∑ j ∈ Finset.range (2 ^ r), (Nat.choose m j : ZMod 2)) =
          ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ZMod 2) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 2 ^ r))
        intro j _ hj_not
        simp only [Finset.mem_range, not_lt] at hj_not
        rw [Nat.choose_eq_zero_of_lt hj_not]
        simp
      rw [hsub, ← Nat.cast_sum, Nat.sum_range_choose m, ZMod.natCast_eq_zero_iff]
      exact dvd_pow_self 2 hm
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos] at hsum
    simp only [Nat.choose_zero_right, Nat.cast_one] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum]
    decide

/-- Nonempty subsets count in $\mathbb{F}_2$. -/
theorem nonempty_subsets_parity {W : Type*} (accepted : Finset W) {r : ℕ} (hr : 1 ≤ r) :
    (∑ j ∈ Finset.Ico 1 (2 ^ r), ((accepted.powersetCard j).card : ZMod 2)) =
      if accepted.card % 2 ^ r ≠ 0 then 1 else 0 := by
  simpa only [Finset.card_powersetCard] using witness_mod_two_pow_sum accepted.card hr

/-- Bounded ambiguity specialization. -/
theorem bounded_ambiguity_parity {W : Type*} (accepted : Finset W) {d r : ℕ}
    (hr : 1 ≤ r) (hd : d < 2 ^ r) (hcard : accepted.card ≤ d) :
    (∑ j ∈ Finset.Ico 1 (2 ^ r), ((accepted.powersetCard j).card : ZMod 2)) =
      if accepted.Nonempty then 1 else 0 := by
  rw [nonempty_subsets_parity accepted hr, Nat.mod_eq_of_lt (lt_of_le_of_lt hcard hd)]
  simp only [Finset.card_ne_zero]

set_option exponentiation.threshold 300 in
/-- Corollary 4 ($c = 1/2$) exact table-layout identity. -/
theorem half_threshold_layout {n r : ℕ} (hn : 273 + r ≤ n) :
    let k := 2 ^ (n - 273 - r)
    let w := (2 ^ 272 - 3) * 2 ^ r
    k * w + k * w + 3 * 2 ^ (n - 272) = 2 ^ n := by
  intro k w
  have h1 : k * w = (2 ^ 272 - 3) * 2 ^ (n - 273) := by
    dsimp only [k, w]
    rw [mul_left_comm, ← pow_add, show n - 273 - r + r = n - 273 by omega]
  have h2 : (2 ^ 272 - 3) * 2 ^ (n - 273) + (2 ^ 272 - 3) * 2 ^ (n - 273) =
      (2 ^ 272 - 3) * 2 ^ (n - 272) := by
    rw [← two_mul, mul_left_comm, ← pow_succ', show n - 273 + 1 = n - 272 by omega]
  rw [h1, h2, ← Nat.add_mul, Nat.sub_add_cancel (by decide : 3 ≤ 2 ^ 272), ← pow_add,
    show 272 + (n - 272) = n by omega]

end SuperlinearMcsp.AppB
