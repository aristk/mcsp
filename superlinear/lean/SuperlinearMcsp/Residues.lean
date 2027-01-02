/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Witnesses separated by residues modulo a prime power

Every function on the residues modulo p^r has a representation by p^r
binomial coefficients in characteristic p. A term of index j enumerates
subsets of size j of the accepting witnesses. This works even for unbounded
multiplicities and an arbitrary common factor from unread witness bits.
-/

namespace SuperlinearMcsp.Residues

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- Retain precisely the low r base-p digits when the subset size fits. -/
theorem low_digits {A j r : ℕ} (hj : j < p ^ r) :
    (Nat.choose A j : ZMod p) = (Nat.choose (A % p ^ r) j : ZMod p) := by
  induction r generalizing A j with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hj
    simp [hj]
  | succ r ih =>
    rw [pow_succ'] at hj ⊢
    have hdiv : j / p < p ^ r :=
      (Nat.div_lt_iff_lt_mul (Fact.out : Nat.Prime p).pos).mpr (by rwa [Nat.mul_comm])
    have h := ih (A := A / p) hdiv
    rw [ZMod.natCast_eq_natCast_iff] at h ⊢
    refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans
      (Nat.ModEq.trans ?_ Choose.choose_modEq_choose_mod_mul_choose_div_nat.symm)
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
    exact (Nat.ModEq.refl _).mul h

/-- Evaluation in the binomial basis, with a possible constant term. -/
def eval (m : ℕ) (c : ℕ → ZMod p) (A : ℕ) : ZMod p :=
  ∑ j ∈ range m, c j * (Nat.choose A j : ZMod p)

/-- Explicit forward substitution in a unit lower triangular matrix. -/
def coeff (f : ℕ → ZMod p) : ℕ → ℕ → ZMod p
  | 0 => fun _ ↦ 0
  | m + 1 => fun j ↦
    if j = m then f m - eval m (coeff f m) m else coeff f m j

omit [Fact p.Prime] in
theorem interpolate (f : ℕ → ZMod p) {A m : ℕ} (h : A < m) :
    eval m (coeff f m) A = f A := by
  induction m with
  | zero => omega
  | succ m ih =>
    have old : eval m (coeff f (m + 1)) A = eval m (coeff f m) A := by
      unfold eval
      apply sum_congr rfl
      intro j hj
      simp only [coeff, ite_eq_right (Nat.ne_of_lt (mem_range.mp hj))]
    rw [eval, sum_range_succ, ← eval, old]
    simp only [coeff, ite_true]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | lt
    · simp [Nat.choose_self]
    · simp [Nat.choose_eq_zero_of_lt lt, ih lt]

theorem evaluate_residue (f : ℕ → ZMod p) (A r : ℕ) :
    eval (p ^ r) (coeff f (p ^ r)) A = f (A % p ^ r) := by
  have hp := (Fact.out : Nat.Prime p).pos
  refine Eq.trans ?_ (interpolate f (Nat.mod_lt A (pow_pos hp r)))
  unfold eval
  apply sum_congr rfl
  intro j hj
  rw [low_digits (A := A) (mem_range.mp hj)]

/-- Each accepting subset is counted once. Empty subsets and all padded
slots have one prescribed encoding. -/
def subsets {W : Type*} (accepted : Finset W) (m : ℕ) (c : ℕ → ZMod p) : ZMod p :=
  ∑ j ∈ range m, ∑ _s ∈ powersetCard j accepted, c j

omit [Fact p.Prime] in
theorem subsets_eq {W : Type*} (accepted : Finset W) (m : ℕ) (c : ℕ → ZMod p) :
    subsets accepted m c = eval m c accepted.card := by
  unfold subsets eval
  apply sum_congr rfl
  intro j _
  rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

/-- Use the same coefficient table for all inputs with u unread bits.
For a fixed verifier u is independent of the primary input. -/
theorem residue_test (r u : ℕ) (f : ℕ → ZMod p) :
    ∃ c : ℕ → ZMod p, ∀ {W : Type} (accepted : Finset W),
      subsets accepted (p ^ r) c = f ((2 ^ u * accepted.card) % p ^ r) := by
  let g := fun a ↦ f ((2 ^ u * a) % p ^ r)
  refine ⟨coeff g (p ^ r), ?_⟩
  intro W accepted
  rw [subsets_eq, evaluate_residue]
  unfold g
  rw [Nat.mul_mod_mod]

/-- A fixed odd prime handles counts 2^k even if k depends on the input. -/
theorem powers_of_two (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  intro h
  have hd : 3 ∣ 2 ^ k := Nat.dvd_of_mod_eq_zero h
  exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hd)

end SuperlinearMcsp.Residues
