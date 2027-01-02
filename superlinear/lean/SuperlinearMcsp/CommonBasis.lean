/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Spectrum
import SuperlinearMcsp.Residues
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The same witness-subset sum for distinct counts and for residues

Convert a nested polynomial to the binomial basis over the prime field.
This also covers within-class collisions and the case where the number of
samples exceeds the characteristic.
-/

namespace SuperlinearMcsp.CommonBasis

open Finset Spectrum

variable {p : ℕ}

theorem raise (n j : ℕ) :
    (n : ZMod p) * n.choose j =
      (j : ZMod p) * n.choose j + (j + 1 : ZMod p) * n.choose (j + 1) := by
  have hh := congrArg (fun z : ℕ ↦ (z : ZMod p)) (Nat.add_one_mul_choose_eq n j)
  rw [Nat.choose_succ_succ'] at hh
  push_cast at hh
  linear_combination hh

def step (a b : ZMod p) (m : ℕ) (c : ℕ → ZMod p) (j : ℕ) :=
  (if j = m then 0 else (j - a) * c j) + (if j = 0 then b else j * c (j - 1))

theorem step_eval (a b : ZMod p) (m : ℕ) (c : ℕ → ZMod p) (n : ℕ) :
    Residues.eval (m + 1) (step a b m c) n = b + (n - a) * Residues.eval m c n := by
  let f (j : ℕ) : ZMod p := (if j = m then 0 else (j - a) * c j) * n.choose j
  let g (j : ℕ) : ZMod p := (if j = 0 then b else (j : ZMod p) * c (j - 1)) * n.choose j
  have split : Residues.eval (m + 1) (step a b m c) n =
      (∑ j ∈ range (m+1), f j) + ∑ j ∈ range (m+1), g j := by
    simp only [Residues.eval, step, f, g, add_mul, sum_add_distrib]
  rw [split, sum_range_succ f, sum_range_succ' g]
  have eg : g 0 = b := by simp [g]
  have ef : f m = 0 := by simp [f]
  rw [eg, ef, add_zero, ← add_assoc, add_comm _ b, ← sum_add_distrib,
    Residues.eval, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp only [f, g, ite_eq_right (mem_range.mp hj).ne, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linear_combination -(c j) * raise (p := p) n j

variable [Fact p.Prime]

theorem represent (t : Formula (ZMod p)) :
    ∃ c : ℕ → ZMod p, ∀ n : ℕ, Residues.eval t.calls c n = t.eval (n : ZMod p) := by
  induction t with
  | zero => exact ⟨fun _ ↦ 0, by simp [Formula.calls, Formula.eval, Residues.eval]⟩
  | node a b t ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨step a b t.calls c, fun n ↦ ?_⟩
    rw [Formula.calls, add_comm, step_eval, hc, Formula.eval]

/-- The selected prefix length ranges over exactly d slots of the coefficient
table, even if several samples collapse to one residue. -/
theorem count_test {s : Samples} (hp : ¬ p ∣ s.diff) :
    ∃ c : ℕ → ZMod p, ∀ {W : Type} (A : Finset W),
      (A.card ∈ s.yes → Residues.subsets A s.size c = 1) ∧
      (A.card ∈ s.no → Residues.subsets A s.size c = 0) := by
  obtain ⟨t, ht, hy, hn⟩ := normalize hp
  obtain ⟨c, hc⟩ := represent t
  refine ⟨c, ?_⟩
  intro W A
  rw [Residues.subsets_eq, ← ht, hc]
  exact ⟨hy _, hn _⟩

end SuperlinearMcsp.CommonBasis
