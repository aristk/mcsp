/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Nearest
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding an almost weight-preserving binary linear map

This file formalizes the finite rounding step from §5.3. The matrix rows are
vectors over `ZMod 2`; the target permutation acts on input coordinates.
-/

open scoped BigOperators

namespace SuperlinearMcsp.Rounding

open SuperlinearMcsp.Nearest

abbrev V := Nearest.V

def weight {n : ℕ} (x : V n) : ℕ := (Finset.univ.filter fun i => x i ≠ 0).card

def rowSupport {n : ℕ} (rows : Fin n → V n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => rows i j ≠ 0

def rowWeight {n : ℕ} (rows : Fin n → V n) (i : Fin n) : ℕ :=
  (rowSupport rows i).card

def linearMap {n : ℕ} (rows : Fin n → V n) (x : V n) : V n :=
  fun i => ∑ j : Fin n, rows i j * x j

def pairing {n : ℕ} (a x : V n) : ZMod 2 := ∑ j : Fin n, a j * x j

theorem weight_eq_hamming_zero {n : ℕ} (x : V n) :
    weight x = hamming x 0 := by
  simp [weight, hamming, Finset.card_filter]

theorem weight_cons {n : ℕ} (b : ZMod 2) (x : V n) :
    weight (Fin.cons b x) = (if b = 0 then 0 else 1) + weight x := by
  rw [weight_eq_hamming_zero (Fin.cons b x), weight_eq_hamming_zero x]
  unfold hamming
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem pairing_cons {n : ℕ} (a x : V n) (b c : ZMod 2) :
    pairing (Fin.cons b a) (Fin.cons c x) = b * c + pairing a x := by
  unfold pairing
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

def quarterMass {n : ℕ} (x : V n) : ℝ := (3 : ℝ) ^ (n - weight x)

noncomputable def quarterAverage {n : ℕ} (f : V n → ℝ) : ℝ :=
  (∑ x : V n, quarterMass x * f x) / (4 : ℝ) ^ n

theorem weight_le_dimension {n : ℕ} (x : V n) : weight x ≤ n := by
  unfold weight
  simpa using Finset.card_le_univ (Finset.univ.filter fun i => x i ≠ 0)

theorem quarterMass_cons_zero {n : ℕ} (x : V n) :
    quarterMass (Fin.cons 0 x) = 3 * quarterMass x := by
  have hw := weight_cons (0 : ZMod 2) x
  have he : n + 1 - weight (Fin.cons 0 x) = n - weight x + 1 := by
    rw [hw]
    simp
    have hwle := weight_le_dimension x
    omega
  simp only [quarterMass, he, pow_succ]
  ring

theorem quarterMass_cons_one {n : ℕ} (x : V n) :
    quarterMass (Fin.cons 1 x) = quarterMass x := by
  have hw := weight_cons (1 : ZMod 2) x
  have he : n + 1 - weight (Fin.cons 1 x) = n - weight x := by
    rw [hw]
    simp
    omega
  simp [quarterMass, he]

theorem quarterAverage_cons {n : ℕ} (f : V (n + 1) → ℝ) :
    quarterAverage f =
      (3 * quarterAverage (fun y : V n => f (Fin.cons 0 y)) +
        quarterAverage (fun y => f (Fin.cons 1 y))) / 4 := by
  unfold quarterAverage
  rw [sum_cons, pow_succ]
  have h0 : ∑ y : V n, quarterMass (Fin.cons 0 y) * f (Fin.cons 0 y) =
      3 * ∑ y : V n, quarterMass y * f (Fin.cons 0 y) := by
    simp_rw [quarterMass_cons_zero]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
  have h1 : ∑ y : V n, quarterMass (Fin.cons 1 y) * f (Fin.cons 1 y) =
      ∑ y : V n, quarterMass y * f (Fin.cons 1 y) := by simp_rw [quarterMass_cons_one]
  rw [h0, h1]
  field_simp

theorem quarterAverage_one : ∀ n : ℕ,
    quarterAverage (fun _ : V n => (1 : ℝ)) = 1 := by
  intro n
  induction n with
  | zero => simp [quarterAverage, quarterMass, weight]
  | succ n ih =>
      rw [quarterAverage_cons]
      norm_num [ih]

theorem quarterAverage_sub {n : ℕ} (f g : V n → ℝ) :
    quarterAverage (fun x => f x - g x) = quarterAverage f - quarterAverage g := by
  unfold quarterAverage
  have hsum :
      (∑ x : V n, quarterMass x * (f x - g x)) =
        (∑ x : V n, quarterMass x * f x) - ∑ x : V n, quarterMass x * g x := by
    calc
      _ = ∑ x : V n, (quarterMass x * f x - quarterMass x * g x) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = _ := by rw [← Finset.sum_sub_distrib]
  rw [hsum]
  ring

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := a.val_lt
  by_cases h : a.val = 0
  · exact Or.inl (ZMod.val_eq_zero a |>.mp h)
  · have hval : a.val = 1 := by omega
    exact Or.inr ((ZMod.val_eq_one (by norm_num) a).mp hval)

theorem zmod2_add_one_ne_zero_iff (a : ZMod 2) : a + 1 ≠ 0 ↔ a = 0 := by
  rcases zmod2_cases a with h | h
  · simp [h]
  · rw [h]
    have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
    have hone : (1 : ZMod 2) + 1 = 2 := by norm_num
    rw [hone]
    constructor
    · intro hne
      exact False.elim (hne htwo)
    · intro heq
      norm_num at heq

theorem zmod2_ne_zero_eq_one (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  have hval : a.val ≠ 0 := by
    intro hz
    exact ha ((ZMod.val_eq_zero a).mp hz)
  have hlt : a.val < 2 := a.val_lt
  have hone : a.val = 1 := by omega
  exact (ZMod.val_eq_one (by norm_num) a).mp hone

theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  calc
    (1 : ZMod 2) + 1 = 2 := by norm_num
    _ = 0 := ZMod.natCast_self 2

theorem quarter_parity (n : ℕ) (a : V n) :
    quarterAverage (fun x => if pairing a x ≠ 0 then 1 else 0) =
      (1 - (1 / 2 : ℝ) ^ weight a) / 2 := by
  induction n with
  | zero =>
      have ha : a = 0 := by ext j; exact Fin.elim0 j
      subst a
      simp [quarterAverage, quarterMass, weight, pairing]
  | succ n ih =>
      let a₀ : ZMod 2 := a 0
      let a' : V n := fun j => a j.succ
      have haeq : a = Fin.cons a₀ a' := by
        funext j
        refine Fin.cases ?_ ?_ j <;> simp [a₀, a']
      have hwt : weight a = (if a₀ = 0 then 0 else 1) + weight a' := by
        rw [haeq, weight_cons]
      have hbranch0 :
          (fun y : V n => if pairing a (Fin.cons 0 y) ≠ 0 then (1 : ℝ) else 0) =
            fun y => if pairing a' y ≠ 0 then (1 : ℝ) else 0 := by
        funext y
        rw [haeq, pairing_cons]
        simp [a₀]
      have hbranch1zero : a₀ = 0 →
          (fun y : V n => if pairing a (Fin.cons 1 y) ≠ 0 then (1 : ℝ) else 0) =
            fun y => if pairing a' y ≠ 0 then (1 : ℝ) else 0 := by
        intro hz
        funext y
        rw [haeq, pairing_cons]
        simp [a₀, hz]
      have hbranch1one : a₀ = 1 →
          (fun y : V n => if pairing a (Fin.cons 1 y) ≠ 0 then (1 : ℝ) else 0) =
            fun y => (1 : ℝ) - (if pairing a' y ≠ 0 then 1 else 0) := by
        intro hone
        funext y
        rw [haeq, pairing_cons, hone]
        by_cases hy : pairing a' y = 0
        · simp [hy]
        · have hyone : pairing a' y = 1 := zmod2_ne_zero_eq_one _ hy
          simp [hyone, zmod2_one_add_one]
      rw [quarterAverage_cons]
      change (3 * quarterAverage (fun y : V n =>
        if pairing a (Fin.cons 0 y) ≠ 0 then 1 else 0) +
        quarterAverage (fun y : V n =>
        if pairing a (Fin.cons 1 y) ≠ 0 then 1 else 0)) / 4 =
          (1 - (1 / 2 : ℝ) ^ weight a) / 2
      rw [hbranch0]
      by_cases hz : a₀ = 0
      · rw [hbranch1zero hz]
        have hwtZero : weight a = weight a' := by simpa [hz] using hwt
        rw [hwtZero]
        rw [ih a']
        ring
      · have hone : a₀ = 1 := zmod2_ne_zero_eq_one _ hz
        rw [hbranch1one hone, quarterAverage_sub, quarterAverage_one]
        have hwtOne : weight a = 1 + weight a' := by simpa [hone] using hwt
        rw [hwtOne]
        have hi := ih a'
        rw [hi]
        have hpow : (1 / 2 : ℝ) ^ (1 + weight a') =
            (1 / 2 : ℝ) ^ weight a' * (1 / 2 : ℝ) := by
          rw [Nat.add_comm 1 (weight a'), pow_succ]
        rw [hpow]
        ring

theorem average_sub {n : ℕ} (f g : V n → ℝ) :
    average (fun x => f x - g x) = average f - average g := by
  unfold average
  have hs : (∑ x : V n, (f x - g x)) =
      (∑ x : V n, f x) - ∑ x : V n, g x := by
    rw [Finset.sum_sub_distrib]
  rw [hs]
  ring

theorem average_sum {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → V n → ℝ) :
    average (fun x => ∑ i, f i x) = ∑ i, average (f i) := by
  unfold average
  rw [← Finset.sum_div, Finset.sum_comm]

theorem quarterAverage_sum {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → V n → ℝ) :
    quarterAverage (fun x => ∑ i, f i x) = ∑ i, quarterAverage (f i) := by
  unfold quarterAverage
  have hmul :
      (∑ x : V n, quarterMass x * ∑ i, f i x) =
        ∑ x : V n, ∑ i, quarterMass x * f i x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mul_sum]
  rw [hmul, ← Finset.sum_div, Finset.sum_comm]

theorem weight_eq_sum {n : ℕ} (x : V n) :
    weight x = ∑ i : Fin n, if x i ≠ 0 then 1 else 0 := by
  calc
    weight x = (Finset.univ.filter fun i => x i ≠ 0).card := rfl
    _ = ∑ i ∈ Finset.univ.filter (fun i => x i ≠ 0), 1 := by simp
    _ = ∑ i : Fin n, if x i ≠ 0 then 1 else 0 := by
      rw [Finset.sum_filter]

def basis {n : ℕ} (i : Fin n) : V n := fun j => if j = i then 1 else 0

theorem weight_basis {n : ℕ} (i : Fin n) : weight (basis i) = 1 := by
  unfold weight basis
  have hs : Finset.univ.filter (fun j => (if j = i then (1 : ZMod 2) else 0) ≠ 0) = {i} := by
    ext j
    simp
  rw [hs]
  simp

theorem pairing_basis {n : ℕ} (i : Fin n) (x : V n) : pairing (basis i) x = x i := by
  classical
  unfold pairing basis
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hji
    simp [hji]

theorem average_one (n : ℕ) : average (fun _ : V n => (1 : ℝ)) = 1 := by
  unfold average
  simp

theorem uniform_parity (n : ℕ) (a : V n) :
    average (fun x => if pairing a x ≠ 0 then (1 : ℝ) else 0) =
      if weight a = 0 then 0 else 1 / 2 := by
  induction n with
  | zero =>
      have ha : a = 0 := by ext j; exact Fin.elim0 j
      subst a
      simp [average, weight, pairing]
  | succ n ih =>
      let a₀ : ZMod 2 := a 0
      let a' : V n := fun j => a j.succ
      have haeq : a = Fin.cons a₀ a' := by
        funext j
        refine Fin.cases ?_ ?_ j <;> simp [a₀, a']
      have hwt : weight a = (if a₀ = 0 then 0 else 1) + weight a' := by
        rw [haeq, weight_cons]
      have hbranch0 :
          (fun y : V n => if pairing a (Fin.cons 0 y) ≠ 0 then (1 : ℝ) else 0) =
            fun y => if pairing a' y ≠ 0 then (1 : ℝ) else 0 := by
        funext y
        rw [haeq, pairing_cons]
        simp [a₀]
      have hbranch1zero : a₀ = 0 →
          (fun y : V n => if pairing a (Fin.cons 1 y) ≠ 0 then (1 : ℝ) else 0) =
            fun y => if pairing a' y ≠ 0 then (1 : ℝ) else 0 := by
        intro hz
        funext y
        rw [haeq, pairing_cons]
        simp [a₀, hz]
      have hbranch1one : a₀ = 1 →
          (fun y : V n => if pairing a (Fin.cons 1 y) ≠ 0 then (1 : ℝ) else 0) =
            fun y => 1 - (if pairing a' y ≠ 0 then (1 : ℝ) else 0) := by
        intro hone
        funext y
        rw [haeq, pairing_cons, hone]
        by_cases hy : pairing a' y = 0
        · simp [hy]
        · have hyone : pairing a' y = 1 := zmod2_ne_zero_eq_one _ hy
          simp [hyone, zmod2_one_add_one]
      rw [average_cons]
      change (average (fun y : V n =>
        if pairing a (Fin.cons 0 y) ≠ 0 then (1 : ℝ) else 0) +
        average (fun y : V n =>
        if pairing a (Fin.cons 1 y) ≠ 0 then (1 : ℝ) else 0)) / 2 = _
      rw [congrArg (average : (V n → ℝ) → ℝ) hbranch0]
      by_cases hz : a₀ = 0
      · rw [hbranch1zero hz]
        have hwtZero : weight a = weight a' := by simpa [hz] using hwt
        rw [hwtZero]
        simpa using ih a'
      · have hone : a₀ = 1 := zmod2_ne_zero_eq_one _ hz
        rw [hbranch1one hone, average_sub, average_one, hwt]
        simp [hone]

theorem average_weight (n : ℕ) : average (fun x : V n => (weight x : ℝ)) = n / 2 := by
  have hcoord (i : Fin n) :
      average (fun x : V n => if x i ≠ 0 then (1 : ℝ) else 0) = 1 / 2 := by
    have hwt := weight_basis i
    simpa [pairing_basis, hwt] using uniform_parity n (basis i)
  rw [show (fun x : V n => (weight x : ℝ)) =
      fun x => ∑ i : Fin n, if x i ≠ 0 then (1 : ℝ) else 0 from by
        funext x
        exact_mod_cast weight_eq_sum x]
  rw [average_sum]
  simp_rw [hcoord]
  simp
  ring

theorem quarterAverage_add {n : ℕ} (f g : V n → ℝ) :
    quarterAverage (fun x => f x + g x) = quarterAverage f + quarterAverage g := by
  unfold quarterAverage
  have hs :
      (∑ x : V n, quarterMass x * (f x + g x)) =
        (∑ x : V n, quarterMass x * f x) + ∑ x : V n, quarterMass x * g x := by
    calc
      _ = ∑ x : V n, (quarterMass x * f x + quarterMass x * g x) := by
        apply Finset.sum_congr rfl
        intro x hx
        ring
      _ = _ := Finset.sum_add_distrib
  rw [hs]
  ring

theorem quarterAverage_mono {n : ℕ} {f g : V n → ℝ} (h : ∀ x, f x ≤ g x) :
    quarterAverage f ≤ quarterAverage g := by
  unfold quarterAverage
  have hsum : (∑ x : V n, quarterMass x * f x) ≤
      ∑ x : V n, quarterMass x * g x := by
    apply Finset.sum_le_sum
    intro x hx
    exact mul_le_mul_of_nonneg_left (h x) (by unfold quarterMass; positivity)
  exact div_le_div_of_nonneg_right hsum (by positivity)

theorem quarterAverage_const {n : ℕ} (c : ℝ) :
    quarterAverage (fun _ : V n => c) = c := by
  have hconst : quarterAverage (fun _ : V n => c) =
      c * quarterAverage (fun _ : V n => (1 : ℝ)) := by
    unfold quarterAverage
    simp only [mul_one]
    rw [← Finset.sum_mul,mul_comm _ c,mul_div_assoc]
  rw [hconst, quarterAverage_one, mul_one]

theorem average_mono {n : ℕ} {f g : V n → ℝ} (h : ∀ x, f x ≤ g x) :
    average f ≤ average g := by
  unfold average
  apply div_le_div_of_nonneg_right
  · apply Finset.sum_le_sum
    intro x hx
    exact h x
  · positivity

theorem average_const {n : ℕ} (c : ℝ) : average (fun _ : V n => c) = c := by
  unfold average
  simp

theorem rowWeight_eq_weight {n : ℕ} (rows : Fin n → V n) (i : Fin n) :
    rowWeight rows i = weight (rows i) := rfl

def badRowCount {n : ℕ} (rows : Fin n → V n) : ℕ :=
  (Finset.univ.filter fun i => rowWeight rows i ≠ 1).card

theorem quarter_linear_weight {n : ℕ} (rows : Fin n → V n) :
    quarterAverage (fun x : V n => (weight (linearMap rows x) : ℝ)) =
      ∑ i : Fin n, (1 - (1 / 2 : ℝ) ^ rowWeight rows i) / 2 := by
  rw [show (fun x : V n => (weight (linearMap rows x) : ℝ)) =
      fun x => ∑ i : Fin n, if linearMap rows x i ≠ 0 then (1 : ℝ) else 0 from by
        funext x
        exact_mod_cast weight_eq_sum (linearMap rows x)]
  rw [quarterAverage_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rowWeight_eq_weight rows i]
  exact quarter_parity n (rows i)

theorem quarterAverage_weight (n : ℕ) :
    quarterAverage (fun x : V n => (weight x : ℝ)) = n / 4 := by
  have hcoord (i : Fin n) :
      quarterAverage (fun x : V n => if x i ≠ 0 then (1 : ℝ) else 0) = 1 / 4 := by
    have hwt := weight_basis i
    calc
      quarterAverage (fun x : V n => if x i ≠ 0 then (1 : ℝ) else 0) =
          (1 - (1 / 2 : ℝ) ^ weight (basis i)) / 2 := by
        simpa [pairing_basis] using quarter_parity n (basis i)
      _ = 1 / 4 := by rw [hwt]; norm_num
  rw [show (fun x : V n => (weight x : ℝ)) =
      fun x => ∑ i : Fin n, if x i ≠ 0 then (1 : ℝ) else 0 from by
        funext x
        exact_mod_cast weight_eq_sum x]
  rw [quarterAverage_sum]
  simp_rw [hcoord]
  simp
  ring

def zeroRowCount {n : ℕ} (rows : Fin n → V n) : ℕ :=
  (Finset.univ.filter fun i => rowWeight rows i = 0).card

def largeRowCount {n : ℕ} (rows : Fin n → V n) : ℕ :=
  (Finset.univ.filter fun i => 2 ≤ rowWeight rows i).card

theorem sum_indicator_card {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (∑ i : Fin n, if p i then (1 : ℝ) else 0) =
      (Finset.univ.filter p).card := by
  rw [← Finset.sum_filter]
  simp

theorem uniform_linear_weight {n : ℕ} (rows : Fin n → V n) :
    average (fun x : V n => (weight (linearMap rows x) : ℝ)) =
      ((n - zeroRowCount rows : ℕ) : ℝ) / 2 := by
  have hrow (i : Fin n) :
      average (fun x : V n => if linearMap rows x i ≠ 0 then (1 : ℝ) else 0) =
        if rowWeight rows i = 0 then 0 else 1 / 2 := by
    rw [rowWeight_eq_weight rows i]
    exact uniform_parity n (rows i)
  rw [show (fun x : V n => (weight (linearMap rows x) : ℝ)) =
      fun x => ∑ i : Fin n, if linearMap rows x i ≠ 0 then (1 : ℝ) else 0 from by
        funext x
        exact_mod_cast weight_eq_sum (linearMap rows x)]
  rw [average_sum]
  simp_rw [hrow]
  have hsum :
      (∑ i : Fin n, if rowWeight rows i = 0 then (0 : ℝ) else 1 / 2) =
        ((n - zeroRowCount rows : ℕ) : ℝ) / 2 := by
    calc
      _ = (∑ i : Fin n, if rowWeight rows i = 0 then (0 : ℝ) else 1) / 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : rowWeight rows i = 0 <;> simp [h]
      _ = ((Finset.univ.filter fun i => rowWeight rows i ≠ 0).card : ℝ) / 2 := by
        have hsum :
            (∑ i : Fin n, if rowWeight rows i = 0 then (0 : ℝ) else 1) =
              ∑ i : Fin n, if rowWeight rows i ≠ 0 then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : rowWeight rows i = 0 <;> simp [h]
        rw [hsum, sum_indicator_card]
      _ = _ := by
        have hcounts := Finset.card_filter_add_card_filter_not
          (s := Finset.univ) (fun i : Fin n => rowWeight rows i = 0)
        have hcount : zeroRowCount rows +
            (Finset.univ.filter fun i => rowWeight rows i ≠ 0).card = n := by
          simpa [zeroRowCount, Fintype.card_fin] using hcounts
        have hnonzero : (Finset.univ.filter fun i => rowWeight rows i ≠ 0).card =
            n - zeroRowCount rows := by omega
        rw [hnonzero]
  exact hsum

theorem half_pow_le_four {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) ^ k ≤ 1 / 4 := by
  have h := one_div_pow_le_one_div_pow_of_le (by norm_num : (1 : ℝ) ≤ 2) (m := 2) hk
  simpa [one_div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h

theorem row_quarter_lower {n : ℕ} (rows : Fin n → V n) (i : Fin n) :
    (1 - (1 / 2 : ℝ) ^ rowWeight rows i) / 2 ≥
      (if rowWeight rows i = 0 then (0 : ℝ) else 1 / 4) +
        (if 2 ≤ rowWeight rows i then (1 : ℝ) / 8 else 0) := by
  by_cases h0 : rowWeight rows i = 0
  · simp [h0]
  · by_cases h2 : 2 ≤ rowWeight rows i
    · have hp := half_pow_le_four h2
      have hq : (1 - (1 / 2 : ℝ) ^ rowWeight rows i) / 2 ≥ 3 / 8 := by
        nlinarith [hp]
      have htarget :
          (if rowWeight rows i = 0 then (0 : ℝ) else 1 / 4) +
            (if 2 ≤ rowWeight rows i then (1 : ℝ) / 8 else 0) = 3 / 8 := by
        simp [h0, h2]
        norm_num
      rw [htarget]
      exact hq
    · have h1 : rowWeight rows i = 1 := by omega
      rw [h1]
      norm_num

theorem largeRows_bound {n : ℕ} (ζ : ℝ) (rows : Fin n → V n)
    (hweight : ∀ x : V n,
      |(weight (linearMap rows x) : ℝ) - (weight x : ℝ)| ≤ ζ * n) :
    (largeRowCount rows : ℝ) ≤ 12 * ζ * n := by
  have hupperPoint (x : V n) :
      (weight (linearMap rows x) : ℝ) ≤ (weight x : ℝ) + ζ * n :=
    by have h := (abs_le.mp (hweight x)).2; linarith
  have hupper :
      quarterAverage (fun x : V n => (weight (linearMap rows x) : ℝ)) ≤
        n / 4 + ζ * n := by
    calc
      quarterAverage (fun x : V n => (weight (linearMap rows x) : ℝ)) ≤
          quarterAverage (fun x => (weight x : ℝ) + ζ * n) :=
        quarterAverage_mono hupperPoint
      _ = n / 4 + ζ * n := by rw [quarterAverage_add, quarterAverage_weight, quarterAverage_const]
  have hlower : ((n - zeroRowCount rows : ℕ) : ℝ) / 4 +
      (largeRowCount rows : ℝ) / 8 ≤
      quarterAverage (fun x : V n => (weight (linearMap rows x) : ℝ)) := by
    rw [quarter_linear_weight]
    have hnonzero :
        (∑ i : Fin n, if rowWeight rows i = 0 then (0 : ℝ) else 1 / 4) =
          ((n - zeroRowCount rows : ℕ) : ℝ) / 4 := by
      calc
        _ = ((Finset.univ.filter fun i => rowWeight rows i ≠ 0).card : ℝ) / 4 := by
          have hsum :
              (∑ i : Fin n, if rowWeight rows i = 0 then (0 : ℝ) else 1 / 4) =
                (∑ i : Fin n, if rowWeight rows i ≠ 0 then (1 : ℝ) else 0) / 4 := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro i hi
            by_cases h : rowWeight rows i = 0 <;> simp [h]
          rw [hsum]
          exact congrArg (fun q : ℝ => q / 4) (sum_indicator_card (fun i : Fin n => rowWeight rows i ≠ 0))
        _ = _ := by
          have hc := Finset.card_filter_add_card_filter_not
            (s := Finset.univ) (fun i : Fin n => rowWeight rows i = 0)
          have hcnt : zeroRowCount rows +
              (Finset.univ.filter fun i => rowWeight rows i ≠ 0).card = n := by
            simpa [zeroRowCount, Fintype.card_fin] using hc
          have hnonz : (Finset.univ.filter fun i => rowWeight rows i ≠ 0).card =
              n - zeroRowCount rows := by omega
          rw [hnonz]
    have hlarge :
        (∑ i : Fin n, if 2 ≤ rowWeight rows i then (1 : ℝ) / 8 else 0) =
          (largeRowCount rows : ℝ) / 8 := by
      calc
        _ = (∑ i : Fin n, if 2 ≤ rowWeight rows i then (1 : ℝ) else 0) / 8 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i hi
          by_cases h : 2 ≤ rowWeight rows i <;> simp [h]
        _ = _ := by
          exact congrArg (fun q : ℝ => q / 8)
            (sum_indicator_card (fun i : Fin n => 2 ≤ rowWeight rows i))
    calc
      ((n - zeroRowCount rows : ℕ) : ℝ) / 4 + (largeRowCount rows : ℝ) / 8 =
          ∑ i : Fin n, ((if rowWeight rows i = 0 then (0 : ℝ) else 1 / 4) +
            (if 2 ≤ rowWeight rows i then (1 : ℝ) / 8 else 0)) := by
        rw [← hnonzero, ← hlarge, ← Finset.sum_add_distrib]
      _ ≤ ∑ i : Fin n, (1 - (1 / 2 : ℝ) ^ rowWeight rows i) / 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact row_quarter_lower rows i
      _ = _ := by rfl
  have hzero : (zeroRowCount rows : ℝ) ≤ 2 * ζ * n := by
    have hlowerU : (average (fun x : V n => (weight x : ℝ)) - ζ * n) ≤
        average (fun x => (weight (linearMap rows x) : ℝ)) := by
      calc
        _ = average (fun x : V n => (weight x : ℝ) - ζ * n) := by
          rw [average_sub, average_const]
        _ ≤ _ := average_mono (fun x => by
          have h := (abs_le.mp (hweight x)).1
          linarith)
    rw [average_weight, uniform_linear_weight] at hlowerU
    have hle : zeroRowCount rows ≤ n := by
      simpa [zeroRowCount] using
        (Finset.card_le_univ (Finset.univ.filter fun i : Fin n => rowWeight rows i = 0))
    rw [Nat.cast_sub hle] at hlowerU
    nlinarith
  have hcountle : zeroRowCount rows ≤ n := by
    simpa [zeroRowCount] using
      (Finset.card_le_univ (Finset.univ.filter fun i : Fin n => rowWeight rows i = 0))
  rw [Nat.cast_sub hcountle] at hlower
  nlinarith [hlower, hupper, hzero]

theorem badRows_bound {n : ℕ} (ζ : ℝ) (rows : Fin n → V n)
    (hweight : ∀ x : V n,
      |(weight (linearMap rows x) : ℝ) - (weight x : ℝ)| ≤ ζ * n) :
    (badRowCount rows : ℝ) ≤ 14 * ζ * n := by
  have hz : (zeroRowCount rows : ℝ) ≤ 2 * ζ * n := by
    have hlowerU : average (fun x : V n => (weight x : ℝ)) - ζ * n ≤
        average (fun x => (weight (linearMap rows x) : ℝ)) := by
      calc
        _ = average (fun x : V n => (weight x : ℝ) - ζ * n) := by
          rw [average_sub, average_const]
        _ ≤ _ := average_mono (fun x => by
          have h := (abs_le.mp (hweight x)).1
          linarith)
    rw [average_weight, uniform_linear_weight] at hlowerU
    have hle : zeroRowCount rows ≤ n := by
      simpa [zeroRowCount] using
        (Finset.card_le_univ (Finset.univ.filter fun i : Fin n => rowWeight rows i = 0))
    rw [Nat.cast_sub hle] at hlowerU
    nlinarith
  have hr : (largeRowCount rows : ℝ) ≤ 12 * ζ * n :=
    largeRows_bound ζ rows hweight
  let bad : Finset (Fin n) := Finset.univ.filter fun i => rowWeight rows i ≠ 1
  let zero : Finset (Fin n) := Finset.univ.filter fun i => rowWeight rows i = 0
  let large : Finset (Fin n) := Finset.univ.filter fun i => 2 ≤ rowWeight rows i
  have hsub : bad ⊆ zero ∪ large := by
    intro i hi
    have hbad : rowWeight rows i ≠ 1 := (Finset.mem_filter.mp hi).2
    by_cases h0 : rowWeight rows i = 0
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩))
    · have h2 : 2 ≤ rowWeight rows i := by omega
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
  have hcard : badRowCount rows ≤ zeroRowCount rows + largeRowCount rows := by
    dsimp [badRowCount, zeroRowCount, largeRowCount, bad, zero, large]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (badRowCount rows : ℝ) ≤
      (zeroRowCount rows : ℝ) + (largeRowCount rows : ℝ) := by exact_mod_cast hcard
  nlinarith [hz, hr, hcardR]

theorem rowSupport_card_eq_one_iff {n : ℕ} (rows : Fin n → V n) (i : Fin n) :
    rowWeight rows i = 1 ↔ ∃ j, rowSupport rows i = {j} := by
  simp [rowWeight, Finset.card_eq_one]

noncomputable def selectedIndex {n : ℕ} (rows : Fin n → V n) (i : Fin n)
    (hi : rowWeight rows i = 1) : Fin n :=
  Classical.choose ((rowSupport_card_eq_one_iff rows i).mp hi)

theorem selectedIndex_mem {n : ℕ} (rows : Fin n → V n) (i : Fin n)
    (hi : rowWeight rows i = 1) : selectedIndex rows i hi ∈ rowSupport rows i := by
  change Classical.choose ((rowSupport_card_eq_one_iff rows i).mp hi) ∈ rowSupport rows i
  have hset := Classical.choose_spec ((rowSupport_card_eq_one_iff rows i).mp hi)
  have hm : Classical.choose ((rowSupport_card_eq_one_iff rows i).mp hi) ∈
      ({Classical.choose ((rowSupport_card_eq_one_iff rows i).mp hi)} : Finset (Fin n)) := by simp
  exact (congrArg (fun s : Finset (Fin n) =>
    Classical.choose ((rowSupport_card_eq_one_iff rows i).mp hi) ∈ s) hset).mpr hm

theorem selectedIndex_unique {n : ℕ} (rows : Fin n → V n) (i j : Fin n)
    (hi : rowWeight rows i = 1) (hj : rows i j ≠ 0) :
    j = selectedIndex rows i hi := by
  have hjmem : j ∈ rowSupport rows i := by simp [rowSupport, hj]
  have hset := Classical.choose_spec ((rowSupport_card_eq_one_iff rows i).mp hi)
  have hm : j ∈ {Classical.choose ((rowSupport_card_eq_one_iff rows i).mp hi)} :=
    (congrArg (fun s : Finset (Fin n) => j ∈ s) hset).mp hjmem
  simpa [selectedIndex] using Finset.mem_singleton.mp hm

noncomputable def rangeRepresentative {n : ℕ} (f : Fin n → Fin n)
    (y : Finset.univ.image f) : Fin n :=
  Classical.choose (Finset.mem_image.mp y.property)

theorem rangeRepresentative_spec {n : ℕ} (f : Fin n → Fin n)
    (y : Finset.univ.image f) : f (rangeRepresentative f y) = y.val := by
  exact (Classical.choose_spec (Finset.mem_image.mp y.property)).2

theorem perm_close_to_function {n : ℕ} (f : Fin n → Fin n) :
    ∃ p : Equiv.Perm (Fin n),
      (Finset.univ.filter fun i => p i ≠ f i).card +
          (Finset.univ.image f).card ≤ n := by
  classical
  let r : Finset.univ.image f → Fin n := rangeRepresentative f
  have hr : Function.Injective r := by
    intro a b hab
    apply Subtype.ext
    have ha := rangeRepresentative_spec f a
    have hb := rangeRepresentative_spec f b
    change rangeRepresentative f a = rangeRepresentative f b at hab
    have h := congrArg f hab
    rw [ha, hb] at h
    exact h
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair r
    (fun y : Finset.univ.image f => y.val) hr Subtype.val_injective
  let reps : Finset (Fin n) := Finset.univ.image r
  have hreps_card : reps.card = (Finset.univ.image f).card := by
    dsimp [reps]
    simpa using (Finset.card_image_of_injective Finset.univ hr)
  let agree : Finset (Fin n) := Finset.univ.filter fun i => p i = f i
  have hreps_agree : reps ⊆ agree := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨y, hy, rfl⟩
    simp only [agree, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hp y, rangeRepresentative_spec f y]
  have hagree_card : agree.card + (Finset.univ.filter fun i => p i ≠ f i).card = n := by
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (fun i : Fin n => p i = f i)
    simpa [agree, Fintype.card_fin] using this
  have hcard : (Finset.univ.image f).card ≤ agree.card := by
    calc
      (Finset.univ.image f).card = reps.card := hreps_card.symm
      _ ≤ agree.card := Finset.card_le_card hreps_agree
  refine ⟨p, ?_⟩
  omega

noncomputable def rowSelector {n : ℕ} (rows : Fin n → V n) (i : Fin n) : Fin n :=
  if h : rowWeight rows i = 1 then selectedIndex rows i h else i

theorem linearMap_row_eq_selector {n : ℕ} (rows : Fin n → V n) (x : V n)
    (i : Fin n) (hi : rowWeight rows i = 1) :
    linearMap rows x i = x (rowSelector rows i) := by
  classical
  let j := selectedIndex rows i hi
  have hset : rowSupport rows i = {j} := by
    dsimp [j, selectedIndex]
    exact Classical.choose_spec ((rowSupport_card_eq_one_iff rows i).mp hi)
  have hjmem : j ∈ rowSupport rows i := by
    simpa [j] using selectedIndex_mem rows i hi
  have hjnz : rows i j ≠ 0 := by simpa [rowSupport] using hjmem
  have hj : rows i j = 1 := zmod2_ne_zero_eq_one _ hjnz
  have hsum : (∑ k : Fin n, rows i k * x k) = rows i j * x j := by
    apply Finset.sum_eq_single j
    · intro k hk hkj
      have hkzero : rows i k = 0 := by
        by_contra hk0
        have hkmem : k ∈ rowSupport rows i := by simp [rowSupport, hk0]
        have hkeq : k = j := by
          have : k ∈ ({j} : Finset (Fin n)) :=
            (congrArg (fun s : Finset (Fin n) => k ∈ s) hset).mp hkmem
          simpa using this
        exact hkj hkeq
      simp [hkzero]
    · intro hjnot
      simp at hjnot
  change (∑ k : Fin n, rows i k * x k) = x (rowSelector rows i)
  rw [hsum, hj, one_mul]
  simp [rowSelector, hi, j]

theorem linearMap_close_selector {n : ℕ} (rows : Fin n → V n) (x : V n) :
    hamming (linearMap rows x) (fun i => x (rowSelector rows i)) ≤
      (Finset.univ.filter fun i => rowWeight rows i ≠ 1).card := by
  classical
  unfold hamming
  calc
    (∑ i : Fin n, if linearMap rows x i ≠ (fun i => x (rowSelector rows i)) i then 1 else 0) ≤
        ∑ i : Fin n, if rowWeight rows i ≠ 1 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : rowWeight rows i = 1
      · simp [linearMap_row_eq_selector rows x i h]
      · by_cases heq : linearMap rows x i ≠ (fun i => x (rowSelector rows i)) i <;> simp [h, heq]
    _ = (Finset.univ.filter fun i => rowWeight rows i ≠ 1).card := by
      rw [← Finset.sum_filter]
      simp

theorem hamming_comp_le {n : ℕ} (x : V n) (f g : Fin n → Fin n) :
    hamming (fun i => x (f i)) (fun i => x (g i)) ≤
      (Finset.univ.filter fun i => f i ≠ g i).card := by
  classical
  unfold hamming
  calc
    (∑ i : Fin n, if x (f i) ≠ x (g i) then 1 else 0) ≤
        ∑ i : Fin n, if f i ≠ g i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      by_cases h : f i = g i
      · simp [h]
      · split_ifs <;> norm_num
    _ = (Finset.univ.filter fun i => f i ≠ g i).card := by
      rw [← Finset.sum_filter]
      simp

theorem round_from_bad_rows {n : ℕ} (ζ : ℝ)
    (rows : Fin n → V n)
    (hweight : ∀ x : V n,
      |(weight (linearMap rows x) : ℝ) - (weight x : ℝ)| ≤ ζ * n)
    (hbad : (badRowCount rows : ℝ) ≤ 14 * ζ * n) :
    ∃ f : Equiv.Perm (Fin n), ∀ x : V n,
      (hamming (linearMap rows x) (fun i => x (f i)) : ℝ) ≤ 29 * ζ * n := by
  classical
  let r := Finset.univ.image (rowSelector rows)
  let missed : Finset (Fin n) := Finset.univ \ r
  let indicator : V n := fun j => if j ∈ missed then 1 else 0
  have hindicatorWeight : weight indicator = missed.card := by
    unfold weight
    have hs : Finset.univ.filter (fun j => indicator j ≠ 0) = missed := by
      ext j
      simp [indicator]
    rw [hs]
  have hselectorZero (i : Fin n) : indicator (rowSelector rows i) = 0 := by
    simp only [indicator]
    have hir : rowSelector rows i ∈ r := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hnot : rowSelector rows i ∉ missed := by
      simp [missed, hir]
    simp [hnot]
  have hLweight : weight (linearMap rows indicator) ≤ badRowCount rows := by
    have hclose := linearMap_close_selector rows indicator
    rw [show (fun i => indicator (rowSelector rows i)) = (fun _ => (0 : ZMod 2)) from
      funext hselectorZero] at hclose
    have hzeroFn : (fun _ : Fin n => (0 : ZMod 2)) = (0 : V n) := by
      ext i
      simp
    rw [hzeroFn] at hclose
    have hclose' : hamming (linearMap rows indicator) 0 ≤ badRowCount rows := by
      simpa [badRowCount] using hclose
    rw [weight_eq_hamming_zero]
    simpa [badRowCount] using hclose'
  have hmissBound : (missed.card : ℝ) ≤ (badRowCount rows : ℝ) + ζ * n := by
    have happrox := hweight indicator
    have hlow := (abs_le.mp happrox).1
    have hL : (weight (linearMap rows indicator) : ℝ) ≤ (badRowCount rows : ℝ) := by
      exact_mod_cast hLweight
    rw [hindicatorWeight] at hlow
    nlinarith
  obtain ⟨f, hf⟩ := perm_close_to_function (rowSelector rows)
  have hdiff :
      ((Finset.univ.filter fun i => f i ≠ rowSelector rows i).card : ℝ) ≤
        (missed.card : ℝ) := by
    have hcard := hf
    have hrange : r.card = (Finset.univ.image (rowSelector rows)).card := rfl
    have hmiss : missed.card + r.card = n := by
      dsimp [missed, r]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      have hle : (Finset.univ.image (rowSelector rows)).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.image (rowSelector rows))
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hrange] at hmiss
    have hnat :
        (Finset.univ.filter fun i => f i ≠ rowSelector rows i).card ≤ missed.card := by
      omega
    exact_mod_cast hnat
  refine ⟨f, ?_⟩
  intro x
  have htri := hamming_triangle (linearMap rows x)
    (fun i => x (rowSelector rows i)) (fun i => x (f i))
  have hfirst := linearMap_close_selector rows x
  have hsecond := hamming_comp_le x (rowSelector rows) f
  have htriR :
      (hamming (linearMap rows x) (fun i => x (f i)) : ℝ) ≤
        (hamming (linearMap rows x) (fun i => x (rowSelector rows i)) : ℝ) +
          (hamming (fun i => x (rowSelector rows i)) (fun i => x (f i)) : ℝ) := by
    exact_mod_cast htri
  have hfirstR :
      (hamming (linearMap rows x) (fun i => x (rowSelector rows i)) : ℝ) ≤
        badRowCount rows := by
    exact_mod_cast (by simpa [badRowCount] using hfirst)
  have hsecondR :
      (hamming (fun i => x (rowSelector rows i)) (fun i => x (f i)) : ℝ) ≤
        (Finset.univ.filter fun i => f i ≠ rowSelector rows i).card := by
    exact_mod_cast (by simpa [ne_comm] using hsecond)
  have hconst :
      (hamming (linearMap rows x) (fun i => x (f i)) : ℝ) ≤
        (badRowCount rows : ℝ) + (missed.card : ℝ) := by
    exact htriR.trans (add_le_add hfirstR (hsecondR.trans hdiff))
  nlinarith [hconst, hbad, hmissBound]

theorem round_linear_map {n : ℕ} (ζ : ℝ)
    (rows : Fin n → V n)
    (hweight : ∀ x : V n,
      |(weight (linearMap rows x) : ℝ) - (weight x : ℝ)| ≤ ζ * n) :
    ∃ f : Equiv.Perm (Fin n), ∀ x : V n,
      (hamming (linearMap rows x) (fun i => x (f i)) : ℝ) ≤ 29 * ζ * n := by
  exact round_from_bad_rows ζ rows hweight (badRows_bound ζ rows hweight)

end SuperlinearMcsp.Rounding
