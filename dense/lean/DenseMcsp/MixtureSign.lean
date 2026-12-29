/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential

set_option linter.unusedSectionVars false

/-!
# Sign average of one output bit of the mixture code (§4.1, intersecting code)

An output bit is the sum of `T` independent terms; each term is zero with probability `1/2` and
otherwise a uniformly chosen coordinate of `z`. The average of `(-1)^{bit}` over all choices is
`(1 - |z|/L)^T`.
-/

namespace DenseMcsp

open Finset

/-- `(-1)^v` for `v ∈ 𝔽₂`. -/
def sgn (v : ZMod 2) : ℝ := if v = 0 then 1 else -1

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hc : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;> simp [sgn, h11, h10]

variable {L : ℕ} (T : ℕ)

/-- The value of an output bit for the choice `ω` of terms. -/
def mixVal (z : Fin L → ZMod 2) (ω : Fin T → Bool × Fin L) : ZMod 2 :=
  ∑ k, if (ω k).1 then z (ω k).2 else 0

theorem sgn_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

theorem mix_sign_sum (z : Fin L → ZMod 2) :
    ∑ ω : Fin T → Bool × Fin L, sgn (mixVal T z ω) =
      (2 * L - 2 * (univ.filter fun c => z c ≠ 0).card : ℝ) ^ T := by
  classical
  set g : Bool × Fin L → ℝ := fun x => sgn (if x.1 then z x.2 else 0) with hg
  have h1 : ∀ ω : Fin T → Bool × Fin L, sgn (mixVal T z ω) = ∏ k, g (ω k) := by
    intro ω
    rw [mixVal, sgn_sum]
  have h2 : ∑ x : Bool × Fin L, g x = 2 * L - 2 * (univ.filter fun c => z c ≠ 0).card := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [hg, ite_true, Bool.false_eq_true, ite_false]
    have h0 : sgn 0 = 1 := by simp [sgn]
    simp only [h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h3 : ∑ c : Fin L, sgn (z c) =
        ∑ c : Fin L, (1 - 2 * (if z c ≠ 0 then (1 : ℝ) else 0)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : z c = 0 <;> simp [sgn, h]; norm_num
    rw [h3, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_filter]
    simp
    ring
  simp only [h1]
  rw [← h2]
  have h4 : (∑ x : Bool × Fin L, g x) ^ T = ∏ _k : Fin T, ∑ x : Bool × Fin L, g x := by
    simp
  rw [h4, Finset.prod_univ_sum]
  simp [Fintype.piFinset_univ]

theorem mixVal_add (z z' : Fin L → ZMod 2) (ω : Fin T → Bool × Fin L) :
    mixVal T (z + z') ω = mixVal T z ω + mixVal T z' ω := by
  simp only [mixVal, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem card_mix : Fintype.card (Fin T → Bool × Fin L) = (2 * L) ^ T := by
  simp [Fintype.card_prod]

theorem sgn_eq (v : ZMod 2) : sgn v = 1 - 2 * (if v = 1 then (1 : ℝ) else 0) := by
  have hc : v = 0 ∨ v = 1 := by revert v; decide
  rcases hc with rfl | rfl <;> simp [sgn]; norm_num

theorem exp_gamma_le (r : ℝ) (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hT : (64 : ℝ) / 33 ≤ r * T) :
    (1 - r) ^ T ≤ 1 / 4 := by
  have h1 : (1 - r) ^ T ≤ Real.exp (-(r * T)) := by
    calc (1 - r) ^ T ≤ (Real.exp (-r)) ^ T :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-r)]) T
      _ = Real.exp (-(r * T)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : (4 : ℝ) ≤ Real.exp (r * T) := by
    have := Real.quadratic_le_exp_of_nonneg (x := r * T) (by positivity)
    nlinarith
  calc (1 - r) ^ T ≤ Real.exp (-(r * T)) := h1
    _ = (Real.exp (r * T))⁻¹ := by rw [Real.exp_neg]
    _ ≤ 1 / 4 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h2

/-- The sign average of the output bit of `z`. -/
def S (z : Fin L → ZMod 2) : ℝ := (2 * L - 2 * (Finset.univ.filter fun c => z c ≠ 0).card : ℝ) ^ T

theorem pair_count (x y : Fin L → ZMod 2) :
    ((Finset.univ.filter fun ω : Fin T → Bool × Fin L =>
        mixVal T x ω = 1 ∧ mixVal T y ω = 1).card : ℝ) =
      ((2 * L : ℝ) ^ T - S T x - S T y + S T (x + y)) / 4 := by
  classical
  have hind : ∀ ω : Fin T → Bool × Fin L,
      (if mixVal T x ω = 1 ∧ mixVal T y ω = 1 then (1 : ℝ) else 0) =
        (1 - sgn (mixVal T x ω) - sgn (mixVal T y ω) + sgn (mixVal T (x + y) ω)) / 4 := by
    intro ω
    rw [mixVal_add, sgn_add]
    have hc : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
    rcases hc (mixVal T x ω) with h1 | h1 <;> rcases hc (mixVal T y ω) with h2 | h2 <;>
      norm_num [h1, h2, sgn]
  have h1 : ((Finset.univ.filter fun ω : Fin T → Bool × Fin L =>
        mixVal T x ω = 1 ∧ mixVal T y ω = 1).card : ℝ) =
      ∑ ω : Fin T → Bool × Fin L, (if mixVal T x ω = 1 ∧ mixVal T y ω = 1 then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [h1]
  simp only [hind]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [mix_sign_sum, mix_sign_sum, mix_sign_sum]
  simp [S, Finset.sum_const]

theorem one_count (z : Fin L → ZMod 2) :
    ((Finset.univ.filter fun ω : Fin T → Bool × Fin L => mixVal T z ω = 1).card : ℝ) =
      ((2 * L : ℝ) ^ T - S T z) / 2 := by
  classical
  have h1 : ((Finset.univ.filter fun ω : Fin T → Bool × Fin L => mixVal T z ω = 1).card : ℝ) =
      ∑ ω : Fin T → Bool × Fin L, (if mixVal T z ω = 1 then (1 : ℝ) else 0) := by
    rw [Finset.card_filter]; push_cast; rfl
  have h2 : ∑ ω : Fin T → Bool × Fin L, sgn (mixVal T z ω) =
      (2 * L : ℝ) ^ T - 2 * ∑ ω : Fin T → Bool × Fin L, (if mixVal T z ω = 1 then (1 : ℝ) else 0) := by
    simp only [sgn_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, card_mix, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [mix_sign_sum] at h2
  rw [h1]
  simp only [S]
  linarith

/-- Weight bound for the low-weight part: a word of weight at least `L/c`... as a real ratio. -/
theorem S_le (z : Fin L → ZMod 2) (hL : 0 < L)
    (hw : (64 : ℝ) / 33 ≤ ((Finset.univ.filter fun c => z c ≠ 0).card : ℝ) / L * T) :
    S T z ≤ (2 * L : ℝ) ^ T / 4 := by
  have hr1 : ((Finset.univ.filter fun c => z c ≠ 0).card : ℝ) / L ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hL)]
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  have hr0 : 0 ≤ ((Finset.univ.filter fun c => z c ≠ 0).card : ℝ) / L := by positivity
  have := exp_gamma_le (T := T) _ hr0 hr1 hw
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h2 : S T z = (2 * L : ℝ) ^ T * (1 - ((Finset.univ.filter fun c => z c ≠ 0).card : ℝ) / L) ^ T := by
    simp only [S]
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h2]
  have hp : (0 : ℝ) ≤ (2 * L : ℝ) ^ T := by positivity
  nlinarith

theorem S_nonneg (z : Fin L → ZMod 2) : 0 ≤ S T z := by
  have : ((Finset.univ.filter fun c => z c ≠ 0).card : ℝ) ≤ L := by
    exact_mod_cast (Finset.card_le_univ _).trans (by simp)
  simp only [S]
  exact pow_nonneg (by linarith) _

end DenseMcsp
