/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Expected distance to a dense subset of the Boolean cube

The proof uses the elementary bounded-differences moment bound on a finite
cube. All sums are unnormalized; averaging is made explicit by division by
`2^n`.
-/

open scoped BigOperators

namespace SuperlinearMcsp.Nearest

abbrev V (n : ℕ) := Fin n → ZMod 2

def hamming {n : ℕ} (x y : V n) : ℕ :=
  ∑ i : Fin n, if x i ≠ y i then 1 else 0

theorem card_V (n : ℕ) : Fintype.card (V n) = 2 ^ n := by
  simp [V]

theorem hamming_self {n : ℕ} (x : V n) : hamming x x = 0 := by
  simp [hamming]

theorem hamming_comm {n : ℕ} (x y : V n) : hamming x y = hamming y x := by
  simp [hamming, ne_comm]

theorem hamming_triangle {n : ℕ} (x y z : V n) :
    hamming x z ≤ hamming x y + hamming y z := by
  unfold hamming
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hxz : x i = z i
  · simp [hxz]
  · have hxz' : x i ≠ z i := hxz
    simp [hxz']
    by_cases hxy : x i = y i
    · have hyz : y i ≠ z i := by
        intro hyz
        exact hxz (hxy.trans hyz)
      simp [hxy, hyz]
    · simp [hxy]

noncomputable def average {n : ℕ} (f : V n → ℝ) : ℝ :=
  (∑ x : V n, f x) / (2 : ℝ) ^ n

theorem sum_zmod_two (g : ZMod 2 → ℝ) :
    (∑ b : ZMod 2, g b) = g 0 + g 1 := by
  classical
  let e : Fin 2 ≃ ZMod 2 := (ZMod.finEquiv 2).toEquiv
  calc
    (∑ b : ZMod 2, g b) = ∑ i : Fin 2, g (e i) := (Equiv.sum_comp e g).symm
    _ = g (e 0) + g (e 1) := by
      rw [Fin.sum_univ_succ]
      simp [e, ZMod.finEquiv]
    _ = g 0 + g 1 := by
      congr 1

theorem sum_cons (n : ℕ) (g : V (n + 1) → ℝ) :
    (∑ x : V (n + 1), g x) =
      (∑ y : V n, g (Fin.cons 0 y)) + ∑ y : V n, g (Fin.cons 1 y) := by
  classical
  let e : (ZMod 2) × V n ≃ V (n + 1) :=
    Fin.consEquiv (fun _ : Fin (n + 1) ↦ ZMod 2)
  calc
    (∑ x : V (n + 1), g x) = ∑ p : (ZMod 2) × V n, g (e p) :=
      (Equiv.sum_comp e g).symm
    _ = ∑ b : ZMod 2, ∑ y : V n, g (e (b, y)) := by
      simpa using Fintype.sum_prod_type (fun p : (ZMod 2) × V n ↦ g (e p))
    _ = (∑ y : V n, g (e (0, y))) + ∑ y : V n, g (e (1, y)) :=
      sum_zmod_two (fun b ↦ ∑ y : V n, g (e (b, y)))
    _ = (∑ y : V n, g (Fin.cons 0 y)) + ∑ y : V n, g (Fin.cons 1 y) := by
      simp [e, Fin.consEquiv]

theorem average_cons (n : ℕ) (f : V (n + 1) → ℝ) :
    average f =
      (average (fun y : V n ↦ f (Fin.cons 0 y)) +
        average (fun y : V n ↦ f (Fin.cons 1 y))) / 2 := by
  unfold average
  rw [sum_cons, pow_succ]
  field_simp

theorem hamming_cons_same {n : ℕ} (b : ZMod 2) (x y : V n) :
    hamming (Fin.cons b x) (Fin.cons b y) = hamming x y := by
  unfold hamming
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

theorem hamming_cons_diff (n : ℕ) (x : V n) :
    hamming (Fin.cons 0 x) (Fin.cons 1 x) = 1 := by
  unfold hamming
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

def LipschitzOne {n : ℕ} (f : V n → ℝ) : Prop :=
  ∀ x y, |f x - f y| ≤ (hamming x y : ℝ)

theorem average_cons_diff_le {n : ℕ} {f : V (n + 1) → ℝ}
    (hf : LipschitzOne f) :
    |average (fun y : V n ↦ f (Fin.cons 0 y)) -
      average (fun y : V n ↦ f (Fin.cons 1 y))| ≤ 1 := by
  let f₀ : V n → ℝ := fun y ↦ f (Fin.cons 0 y)
  let f₁ : V n → ℝ := fun y ↦ f (Fin.cons 1 y)
  have hsum :
      |∑ y : V n, (f₀ y - f₁ y)| ≤ (Fintype.card (V n) : ℝ) := by
    calc
      |∑ y : V n, (f₀ y - f₁ y)| ≤ ∑ y : V n, |f₀ y - f₁ y| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y : V n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        have h := hf (Fin.cons 0 y) (Fin.cons 1 y)
        rw [hamming_cons_diff] at h
        exact h
      _ = (Fintype.card (V n) : ℝ) := by simp
  have hcard : (Fintype.card (V n) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast card_V n
  unfold average
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hEq :
      |(∑ y : V n, f₀ y) / (2 : ℝ) ^ n - (∑ y : V n, f₁ y) / (2 : ℝ) ^ n| =
        |∑ y : V n, (f₀ y - f₁ y)| / (2 : ℝ) ^ n := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hpow]
  rw [hEq]
  apply (div_le_iff₀ hpow).2
  simpa [hcard] using hsum

theorem average_mul_left {n : ℕ} (c : ℝ) (f : V n → ℝ) :
    average (fun x ↦ c * f x) = c * average f := by
  unfold average
  rw [← Finset.mul_sum]
  ring

theorem average_exp_centered (n : ℕ) (f : V n → ℝ)
    (hf : LipschitzOne f) (t : ℝ) :
    average (fun x ↦ Real.exp (t * (average f - f x))) ≤
      Real.exp ((n : ℝ) * t ^ 2 / 8) := by
  induction n with
  | zero => simp [average]
  | succ n ih =>
      let f₀ : V n → ℝ := fun y ↦ f (Fin.cons 0 y)
      let f₁ : V n → ℝ := fun y ↦ f (Fin.cons 1 y)
      let μ₀ : ℝ := average f₀
      let μ₁ : ℝ := average f₁
      have hμ : average f = (μ₀ + μ₁) / 2 := by
        simpa [f₀, f₁, μ₀, μ₁] using average_cons n f
      have hf₀ : LipschitzOne f₀ := by
        intro x y
        simpa [f₀, hamming_cons_same] using hf (Fin.cons 0 x) (Fin.cons 0 y)
      have hf₁ : LipschitzOne f₁ := by
        intro x y
        simpa [f₁, hamming_cons_same] using hf (Fin.cons 1 x) (Fin.cons 1 y)
      have hdiff : |μ₀ - μ₁| ≤ 1 := by
        simpa [μ₀, μ₁, f₀, f₁] using average_cons_diff_le hf
      have ih₀ := ih f₀ hf₀
      have ih₁ := ih f₁ hf₁
      have hb₀ : average (fun y : V n ↦
          Real.exp (t * (average f - f (Fin.cons 0 y)))) =
          Real.exp (t * (average f - μ₀)) *
            average (fun y ↦ Real.exp (t * (μ₀ - f₀ y))) := by
        rw [hμ]
        calc
          average (fun y : V n ↦
              Real.exp (t * ((μ₀ + μ₁) / 2 - f (Fin.cons 0 y)))) =
              average (fun y ↦ Real.exp (t * ((μ₀ + μ₁) / 2 - μ₀)) *
                  Real.exp (t * (μ₀ - f₀ y))) := by
            apply congrArg average
            funext y
            simp only [f₀]
            rw [← Real.exp_add]
            congr 1
            ring
          _ = Real.exp (t * ((μ₀ + μ₁) / 2 - μ₀)) *
              average (fun y ↦ Real.exp (t * (μ₀ - f₀ y))) := by
            rw [average_mul_left]
      have hb₁ : average (fun y : V n ↦
          Real.exp (t * (average f - f (Fin.cons 1 y)))) =
          Real.exp (t * (average f - μ₁)) *
            average (fun y ↦ Real.exp (t * (μ₁ - f₁ y))) := by
        rw [hμ]
        calc
          average (fun y : V n ↦
              Real.exp (t * ((μ₀ + μ₁) / 2 - f (Fin.cons 1 y)))) =
              average (fun y ↦ Real.exp (t * ((μ₀ + μ₁) / 2 - μ₁)) *
                  Real.exp (t * (μ₁ - f₁ y))) := by
            apply congrArg average
            funext y
            simp only [f₁]
            rw [← Real.exp_add]
            congr 1
            ring
          _ = Real.exp (t * ((μ₀ + μ₁) / 2 - μ₁)) *
              average (fun y ↦ Real.exp (t * (μ₁ - f₁ y))) := by
            rw [average_mul_left]
      have hmain : average (fun x : V (n + 1) ↦
          Real.exp (t * (average f - f x))) =
          (Real.exp (t * (average f - μ₀)) *
              average (fun y ↦ Real.exp (t * (μ₀ - f₀ y))) +
            Real.exp (t * (average f - μ₁)) *
              average (fun y ↦ Real.exp (t * (μ₁ - f₁ y)))) / 2 := by
        rw [average_cons]
        rw [hb₀, hb₁]
      rw [hmain]
      have hfactor₀ : Real.exp (t * (average f - μ₀)) =
          Real.exp (t * ((μ₁ - μ₀) / 2)) := by rw [hμ]; congr 1; ring
      have hfactor₁ : Real.exp (t * (average f - μ₁)) =
          Real.exp (t * ((μ₀ - μ₁) / 2)) := by rw [hμ]; congr 1; ring
      rw [hfactor₀, hfactor₁]
      have hpos : 0 ≤ Real.exp (t * ((μ₁ - μ₀) / 2)) := (Real.exp_pos _).le
      have hpos' : 0 ≤ Real.exp (t * ((μ₀ - μ₁) / 2)) := (Real.exp_pos _).le
      have hcombine :
          (Real.exp (t * ((μ₁ - μ₀) / 2)) *
              average (fun y ↦ Real.exp (t * (μ₀ - f₀ y))) +
            Real.exp (t * ((μ₀ - μ₁) / 2)) *
              average (fun y ↦ Real.exp (t * (μ₁ - f₁ y)))) / 2 ≤
          (Real.exp (t * ((μ₁ - μ₀) / 2)) +
            Real.exp (t * ((μ₀ - μ₁) / 2))) / 2 *
              Real.exp ((n : ℝ) * t ^ 2 / 8) := by
        have hscaled :
            Real.exp (t * ((μ₁ - μ₀) / 2)) *
                average (fun y ↦ Real.exp (t * (μ₀ - f₀ y))) +
              Real.exp (t * ((μ₀ - μ₁) / 2)) *
                average (fun y ↦ Real.exp (t * (μ₁ - f₁ y))) ≤
            (Real.exp (t * ((μ₁ - μ₀) / 2)) +
              Real.exp (t * ((μ₀ - μ₁) / 2))) * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
          calc
          _ ≤ Real.exp (t * ((μ₁ - μ₀) / 2)) * Real.exp ((n : ℝ) * t ^ 2 / 8) +
                Real.exp (t * ((μ₀ - μ₁) / 2)) * Real.exp ((n : ℝ) * t ^ 2 / 8) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left ih₀ hpos)
              (mul_le_mul_of_nonneg_left ih₁ hpos')
          _ = _ := by ring
        have hscaled₂ :
            (Real.exp (t * ((μ₁ - μ₀) / 2)) *
                average (fun y ↦ Real.exp (t * (μ₀ - f₀ y))) +
              Real.exp (t * ((μ₀ - μ₁) / 2)) *
                average (fun y ↦ Real.exp (t * (μ₁ - f₁ y)))) * 2 ≤
            ((Real.exp (t * ((μ₁ - μ₀) / 2)) +
              Real.exp (t * ((μ₀ - μ₁) / 2))) * Real.exp ((n : ℝ) * t ^ 2 / 8)) * 2 := by
          nlinarith
        have hscaled' := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
          (by norm_num : (0 : ℝ) < 2)).2 hscaled₂
        convert hscaled' using 1
        ring
      have hcosh :
          (Real.exp (t * ((μ₁ - μ₀) / 2)) +
            Real.exp (t * ((μ₀ - μ₁) / 2))) / 2 ≤
          Real.exp (t ^ 2 / 8) := by
        have hneg : t * ((μ₀ - μ₁) / 2) = - (t * ((μ₁ - μ₀) / 2)) := by ring
        rw [hneg, ← Real.cosh_eq]
        have hdiffSq : (μ₁ - μ₀) ^ 2 ≤ 1 := by
          have habs := abs_le.mp hdiff
          nlinarith
        have hhalf : ((μ₁ - μ₀) / 2) ^ 2 ≤ (1 : ℝ) / 4 := by nlinarith
        have hmult := mul_le_mul_of_nonneg_left hhalf (sq_nonneg t)
        have hsq : (t * ((μ₁ - μ₀) / 2)) ^ 2 / 2 ≤ t ^ 2 / 8 := by
          nlinarith [hmult]
        exact (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr hsq)
      have hprod :
          ((Real.exp (t * ((μ₁ - μ₀) / 2)) +
            Real.exp (t * ((μ₀ - μ₁) / 2))) / 2) *
              Real.exp ((n : ℝ) * t ^ 2 / 8) ≤
          Real.exp (t ^ 2 / 8) * Real.exp ((n : ℝ) * t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hcosh (Real.exp_nonneg _)
      calc
        _ ≤ ((Real.exp (t * ((μ₁ - μ₀) / 2)) +
            Real.exp (t * ((μ₀ - μ₁) / 2))) / 2) *
              Real.exp ((n : ℝ) * t ^ 2 / 8) := hcombine
        _ ≤ Real.exp (t ^ 2 / 8) * Real.exp ((n : ℝ) * t ^ 2 / 8) := hprod
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

noncomputable def nearestDistance {n : ℕ} (A : Finset (V n))
    (hA : A.Nonempty) (s : V n) : ℕ :=
  (A.image (fun a ↦ hamming s a)).min' (hA.image _)

theorem nearestDistance_attained {n : ℕ} (A : Finset (V n))
    (hA : A.Nonempty) (s : V n) :
    ∃ a ∈ A, hamming s a = nearestDistance A hA s := by
  have hm := Finset.min'_mem (A.image (fun a ↦ hamming s a)) (hA.image _)
  rcases Finset.mem_image.mp hm with ⟨a, ha, heq⟩
  exact ⟨a, ha, heq⟩

noncomputable def nearestPoint {n : ℕ} (A : Finset (V n)) (hA : A.Nonempty)
    (s : V n) : V n := Classical.choose (nearestDistance_attained A hA s)

theorem nearestPoint_mem {n : ℕ} (A : Finset (V n)) (hA : A.Nonempty) (s : V n) :
    nearestPoint A hA s ∈ A := (Classical.choose_spec (nearestDistance_attained A hA s)).1

theorem nearestPoint_dist {n : ℕ} (A : Finset (V n)) (hA : A.Nonempty) (s : V n) :
    hamming s (nearestPoint A hA s) = nearestDistance A hA s :=
  (Classical.choose_spec (nearestDistance_attained A hA s)).2

theorem nearestDistance_le {n : ℕ} (A : Finset (V n)) (hA : A.Nonempty)
    (s a : V n) (ha : a ∈ A) : nearestDistance A hA s ≤ hamming s a := by
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)

theorem nearestDistance_lipschitz {n : ℕ} (A : Finset (V n)) (hA : A.Nonempty) :
    LipschitzOne (fun s : V n ↦ (nearestDistance A hA s : ℝ)) := by
  intro s t
  have hst : nearestDistance A hA s ≤ hamming s t + nearestDistance A hA t := by
    let a := nearestPoint A hA t
    calc
      nearestDistance A hA s ≤ hamming s a := nearestDistance_le A hA s a (nearestPoint_mem A hA t)
      _ ≤ hamming s t + hamming t a := hamming_triangle s t a
      _ = hamming s t + nearestDistance A hA t := by rw [nearestPoint_dist]
  have hts : nearestDistance A hA t ≤ hamming s t + nearestDistance A hA s := by
    let a := nearestPoint A hA s
    calc
      nearestDistance A hA t ≤ hamming t a := nearestDistance_le A hA t a (nearestPoint_mem A hA s)
      _ ≤ hamming t s + hamming s a := hamming_triangle t s a
      _ = hamming s t + nearestDistance A hA s := by rw [hamming_comm, nearestPoint_dist]
  have hstR : (nearestDistance A hA s : ℝ) ≤ hamming s t + nearestDistance A hA t := by
    exact_mod_cast hst
  have htsR : (nearestDistance A hA t : ℝ) ≤ hamming s t + nearestDistance A hA s := by
    have hts' : nearestDistance A hA t ≤ hamming s t + nearestDistance A hA s := hts
    exact_mod_cast hts'
  rw [abs_le]
  constructor <;> linarith


theorem density_exp_lower (n : ℕ) (δ : ℝ) (A : Finset (V n))
    (hsize : (2 : ℝ) ^ ((1 - δ ^ 2) * (n : ℝ)) ≤ (A.card : ℝ)) :
    Real.exp (-(δ ^ 2) * (n : ℝ)) ≤ (A.card : ℝ) / (2 : ℝ) ^ n := by
  have hlog : Real.log 2 ≤ 1 := by
    exact le_trans Real.log_two_lt_d9.le (by norm_num)
  have hlogpos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrpow_eq :
      (2 : ℝ) ^ ((1 - δ ^ 2) * (n : ℝ)) / (2 : ℝ) ^ n =
        Real.exp (-(δ ^ 2) * (n : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num) _, ← Real.rpow_natCast (2 : ℝ) n,
      Real.rpow_def_of_pos (by norm_num) _]
    rw [← Real.exp_sub]
    congr 1
    ring
  have hpowlower :
      Real.exp (-(δ ^ 2) * (n : ℝ)) ≤
        (2 : ℝ) ^ ((1 - δ ^ 2) * (n : ℝ)) / (2 : ℝ) ^ n := by
    rw [hrpow_eq]
    apply Real.exp_le_exp.mpr
    have hn : 0 ≤ (δ ^ 2) * (n : ℝ) := mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg _)
    have hlogone : 0 ≤ 1 - Real.log 2 := by linarith
    nlinarith [mul_nonneg hn hlogone]
  have hratio :
      (2 : ℝ) ^ ((1 - δ ^ 2) * (n : ℝ)) / (2 : ℝ) ^ n ≤
        (A.card : ℝ) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right hsize hpow.le
  exact hpowlower.trans hratio

theorem nearest_expected_distance (n : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (A : Finset (V n))
    (hsize : (2 : ℝ) ^ ((1 - δ ^ 2) * (n : ℝ)) ≤ (A.card : ℝ)) :
    ∃ x : V n → V n, (∀ s, x s ∈ A) ∧
      (∑ s : V n, (hamming s (x s) : ℝ)) ≤
        (Fintype.card (V n) : ℝ) * δ * n := by
  have hcard_pos : 0 < A.card := by
    by_contra h
    have hzero : A.card = 0 := Nat.eq_zero_of_not_pos h
    have hpow_pos : 0 < (2 : ℝ) ^ ((1 - δ ^ 2) * (n : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [hzero, Nat.cast_zero] at hsize
    linarith
  have hA : A.Nonempty := Finset.card_pos.mp hcard_pos
  let d : V n → ℝ := fun s ↦ (nearestDistance A hA s : ℝ)
  let μ : ℝ := average d
  let x : V n → V n := fun s ↦ nearestPoint A hA s
  have hμ : μ ≤ δ * n := by
    let t : ℝ := 4 * δ
    have hratio := density_exp_lower n δ A hsize
    have hmgf := average_exp_centered n d (nearestDistance_lipschitz A hA) t
    have hzero (s : V n) (hs : s ∈ A) : d s = 0 := by
      apply le_antisymm
      · dsimp [d]
        have hn : nearestDistance A hA s ≤ 0 := by
          simpa [hamming_self] using nearestDistance_le A hA s s hs
        exact_mod_cast hn
      · positivity
    have hAterm :
        (∑ s ∈ A, Real.exp (t * (μ - d s))) =
          (A.card : ℝ) * Real.exp (t * μ) := by
      calc
        (∑ s ∈ A, Real.exp (t * (μ - d s))) =
            ∑ _s ∈ A, Real.exp (t * μ) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [hzero s hs, sub_zero]
        _ = (A.card : ℝ) * Real.exp (t * μ) := by simp
    have hsubset :
        (∑ s ∈ A, Real.exp (t * (μ - d s))) ≤
          ∑ s : V n, Real.exp (t * (μ - d s)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg A.subset_univ
      intro s hs hnot
      exact (Real.exp_pos _).le
    have hsum :
        (A.card : ℝ) * Real.exp (t * μ) ≤
          ∑ s : V n, Real.exp (t * (μ - d s)) := by
      rw [← hAterm]
      exact hsubset
    have hden : 0 < (2 : ℝ) ^ n := by positivity
    have hlow :
        (A.card : ℝ) / (2 : ℝ) ^ n * Real.exp (t * μ) ≤
          average (fun s ↦ Real.exp (t * (μ - d s))) := by
      unfold average
      have hsum' := div_le_div_of_nonneg_right hsum hden.le
      convert hsum' using 1
      ring
    have hcombine :=
      (mul_le_mul_of_nonneg_right hratio (Real.exp_nonneg _)).trans
        (hlow.trans hmgf)
    rw [← Real.exp_add] at hcombine
    have hexp := (Real.exp_le_exp.mp hcombine)
    dsimp [t] at hexp
    dsimp [μ]
    nlinarith [hexp]
  refine ⟨x, ?_, ?_⟩
  · intro s
    exact nearestPoint_mem A hA s
  · have hsumEq :
        (∑ s : V n, (hamming s (x s) : ℝ)) =
          ∑ s : V n, d s := by
      apply Finset.sum_congr rfl
      intro s hs
      simp [x, d, nearestPoint_dist]
    rw [hsumEq]
    have hcard : (Fintype.card (V n) : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast card_V n
    rw [hcard]
    have hμsum : (∑ s : V n, d s) = (2 : ℝ) ^ n * μ := by
      dsimp [μ, average]
      field_simp
    rw [hμsum]
    nlinarith [hμ, (Nat.cast_nonneg n : (0 : ℝ) ≤ n), (sq_nonneg δ)]


end SuperlinearMcsp.Nearest
