/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Multiplicities from a single RAM word guess

For a table reply r in the prime field, keep the branch precisely if a fresh
guessed word is smaller than the canonical representative of r. A product of
replies then needs only one word guess and comparison per reply. No modular
multiplication is charged as a unit RAM instruction.
-/

namespace SuperlinearMcsp.FieldPath

/-- Number of surviving word guesses with a w-bit register and threshold r. -/
def choices (w r : ℕ) := ∑ x ∈ Finset.range (2 ^ w), if x < r then 1 else 0

theorem choices_eq {w r : ℕ} (h : r ≤ 2 ^ w) : choices w r = r := by
  have he : (Finset.range (2 ^ w)).filter (fun x ↦ x < r) = Finset.range r := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [choices, Finset.sum_boole, he, Finset.card_range, Nat.cast_id]

variable {p w : ℕ} [NeZero p]

theorem choices_cast (h : p ≤ 2 ^ w) (r : ZMod p) :
    (choices w r.val : ZMod p) = r := by
  rw [choices_eq ((Nat.le_of_lt r.val_lt).trans h), ZMod.natCast_zmod_val]

/-- Every surviving path continues with fresh, independent guesses. -/
def paths (w : ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: rs => ∑ x ∈ Finset.range (2 ^ w), if x < r then paths w rs else 0

theorem paths_cons (r : ℕ) (rs : List ℕ) :
    paths w (r :: rs) = choices w r * paths w rs := by
  rw [paths, choices, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

theorem paths_cast (h : p ≤ 2 ^ w) (rs : List (ZMod p)) :
    (paths w (rs.map ZMod.val) : ZMod p) = rs.prod := by
  induction rs with
  | nil => simp [paths]
  | cons r rs ih =>
    rw [List.map_cons, paths_cons, Nat.cast_mul, choices_cast h, ih, List.prod_cons]

/-- The extra accepting path works in every nontrivial characteristic. -/
theorem diagonal {R : Type} [Ring R] [Nontrivial R] {D : Type}
    (network program : D → R) (complement : ∀ x, network x = 1 + program x)
    (description : D) (simulated : program description = network description) : False := by
  have h : (0 : R) + program description = 1 + program description := by
    rw [zero_add, ← complement description]
    exact simulated
  exact zero_ne_one (add_right_cancel h)

end SuperlinearMcsp.FieldPath
