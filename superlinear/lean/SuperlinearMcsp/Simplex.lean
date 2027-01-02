/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Rational routing tables with exact demands

A route includes the two balancing paths and the intermediate vertex. For a
single demand we single out the last of the complete routes, denoted by none.
All other amounts are rounded down. The proof bounds the increase on the last
route and gives a common denominator for any finite library of continuous
padded costs.
-/

noncomputable section

namespace SuperlinearMcsp.Simplex

open Finset Filter Topology

variable {I : Type*} [Fintype I]

def down (x : ℝ) (M : ℕ) := ⌊x * M⌋₊

def blocks (x : Option I → ℝ) (M total : ℕ) : Option I → ℕ
  | some i => down (x (some i)) M
  | none => total - ∑ i, down (x (some i)) M

def amounts (x : Option I → ℝ) (M total : ℕ) (i : Option I) :=
  (blocks x M total i : ℝ) / M

theorem floor_bounds {x : ℝ} {M : ℕ} (hx : 0 ≤ x) (hM : 0 < M) :
    0 ≤ x - (down x M : ℝ) / M ∧ x - (down x M : ℝ) / M < 1 / M := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  constructor
  · rw [sub_nonneg, div_le_iff₀ hm]
    exact Nat.floor_le (mul_nonneg hx hm.le)
  · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm, add_comm]
    exact Nat.lt_floor_add_one _

variable {x : Option I → ℝ} {M total : ℕ}

theorem exact_blocks (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) * M = total) :
    ∑ i, blocks x M total i = total := by
  have h : (∑ i, down (x (some i)) M) ≤ total := by
    have hu : (∑ i, (down (x (some i)) M : ℝ)) ≤ total := by
      rw [← hs, Fintype.sum_option, add_mul, sum_mul]
      have h₀ := mul_nonneg (hx none) (Nat.cast_nonneg (α := ℝ) M)
      refine le_trans ?_ (le_add_of_nonneg_left h₀)
      exact sum_le_sum fun i _ ↦ Nat.floor_le (mul_nonneg (hx _) (Nat.cast_nonneg _))
    exact_mod_cast hu
  rw [Fintype.sum_option]
  exact Nat.sub_add_cancel h

theorem exact_amounts (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) * M = total)
    (hM : 0 < M) : ∑ i, amounts x M total i = ∑ i, x i := by
  unfold amounts
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← Nat.cast_sum, exact_blocks hx hs, ← hs, ← div_eq_mul_inv]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem last_error (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) * M = total) (hM : 0 < M) :
    0 ≤ amounts x M total none - x none ∧
    amounts x M total none - x none ≤ (Fintype.card I : ℝ) / M := by
  have he := exact_amounts hx hs hM
  rw [Fintype.sum_option, Fintype.sum_option] at he
  have hh : amounts x M total none - x none =
      ∑ i, (x (some i) - amounts x M total (some i)) := by
    rw [sum_sub_distrib]
    linarith
  rw [hh]
  constructor
  · exact sum_nonneg fun i _ ↦ (floor_bounds (hx _) hM).1
  · calc
      _ ≤ ∑ _ : I, (1 : ℝ) / M :=
        sum_le_sum fun i _ ↦ (floor_bounds (hx _) hM).2.le
      _ = _ := by simp [div_eq_mul_inv]

variable {grid num : ℕ}

theorem scaled (hg : 0 < grid) (hs : (∑ i, x i) = (num : ℝ) / grid) (n : ℕ) :
    (∑ i, x i) * (↑(grid * n) : ℝ) = ↑(num * n) := by
  rw [hs, Nat.cast_mul, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

theorem approximates (hg : 0 < grid) (hx : ∀ i, 0 ≤ x i)
    (hs : (∑ i, x i) = (num : ℝ) / grid) :
    Tendsto (fun n ↦ amounts x (grid * n) (num * n)) atTop (𝓝 x) := by
  have ht : Tendsto (fun n : ℕ ↦ grid * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hg) tendsto_id
  rw [tendsto_pi_nhds]
  intro i
  cases i with
  | some i =>
    have hu : Tendsto (fun n : ℕ ↦ (↑(grid * n) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp ht
    exact (tendsto_nat_floor_mul_div_atTop (hx (some i))).comp hu
  | none =>
    have hu : Tendsto (fun n : ℕ ↦ x none + (Fintype.card I : ℝ) / ↑(grid * n)) atTop
        (𝓝 (x none)) := by
      simpa only [Function.comp_def, add_zero] using
        (tendsto_const_nhds (x := x none)).add
          ((tendsto_const_div_atTop_nhds_zero_nat (Fintype.card I : ℝ)).comp ht)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact sub_nonneg.mp (last_error hx (scaled hg hs n) (Nat.mul_pos hg hn)).1
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have := (last_error hx (scaled hg hs n) (Nat.mul_pos hg hn)).2
      linarith

/-- All pairs use a single denominator M divisible by the input grid. The
cost may include maxima of finitely many leg loads for uniform padding. -/
theorem simultaneous {A B : Type*} [Finite A] {J : A → Type*} [∀ a, Fintype (J a)]
    (hg : 0 < grid)
    (target : A → B → ℕ) (plans : (a : A) → B → Option (J a) → ℝ)
    (hx : ∀ a b i, 0 ≤ plans a b i)
    (hs : ∀ a b, ∑ i, plans a b i = (target a b : ℝ) / grid)
    (cost : (a : A) → (B → Option (J a) → ℝ) → ℝ) (bound : A → ℝ)
    (hc : ∀ a, ContinuousAt (cost a) (plans a))
    (hpos : ∀ a, 0 < bound a) (hb : ∀ a, cost a (plans a) ≤ bound a) :
    ∃ M : ℕ, 0 < M ∧ grid ∣ M ∧ ∃ q : (a : A) → B → Option (J a) → ℕ,
      (∀ a b, (∑ i, q a b i) * grid = target a b * M) ∧
      ∀ a, cost a (fun b i ↦ (q a b i : ℝ) / M) ≤ 2 * bound a := by
  let approx := fun n a b ↦ amounts (plans a b) (grid * n) (target a b * n)
  have he : ∀ᶠ n in atTop, ∀ a, cost a (approx n a) < 2 * bound a := by
    apply eventually_all.mpr
    intro a
    have hh : Tendsto (fun n ↦ approx n a) atTop (𝓝 (plans a)) :=
      tendsto_pi_nhds.mpr fun b ↦ approximates hg (hx a b) (hs a b)
    exact (show Tendsto (fun n ↦ cost a (approx n a)) atTop (𝓝 (cost a (plans a))) from
      (hc a).tendsto.comp hh).eventually_lt_const (by linarith [hb a, hpos a])
  obtain ⟨n, hn, hcost⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨grid * n, Nat.mul_pos hg hn, dvd_mul_right _ _,
    fun a b ↦ blocks (plans a b) (grid * n) (target a b * n), ?_, fun a ↦ (hcost a).le⟩
  intro a b
  rw [exact_blocks (hx a b) (scaled hg (hs a b) n)]
  ac_rfl

end SuperlinearMcsp.Simplex
