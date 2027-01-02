/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Coarea
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete Sobolev inequality from expansion

Bernoulli's inequality controls one difference of powers. Splitting according
to the larger factor gives a convenient version of Young's inequality without
conjugate norms. We keep the constant explicit for the degree restoration.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

variable {u v r : ℝ}

def factor (r : ℝ) := 1920 * r

theorem factor_pos (hr : 1 < r) : 0 < factor r := by
  unfold factor
  linarith

theorem product_power (hu : 0 ≤ u) (hr : 1 ≤ r) : u * u ^ (r - 1) = u ^ r := by
  have hh := Real.rpow_add_of_nonneg hu (by norm_num : (0 : ℝ) ≤ 1) (sub_nonneg.mpr hr)
  rw [Real.rpow_one, show 1 + (r - 1) = r by ring] at hh
  exact hh.symm

theorem young (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 1 ≤ r) :
    u * v ^ (r - 1) ≤ u ^ r + v ^ r := by
  rcases le_total u v with h | h
  · apply le_trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hv _))
    rw [product_power hv hr]
    exact le_add_of_nonneg_left (Real.rpow_nonneg hu _)
  · apply le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv h (sub_nonneg.mpr hr)) hu)
    rw [product_power hu hr]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hv _)

private theorem slope (hv : 0 ≤ v) (h : v ≤ u) (hr : 1 < r) :
    u ^ r - v ^ r ≤ r * (u - v) * u ^ (r - 1) := by
  rcases (hv.trans h).eq_or_lt with he | hu
  · have := hv.antisymm (h.trans he.ge)
    subst u
    subst v
    simp
  have hl := one_add_mul_self_le_rpow_one_add (s := v / u - 1)
    (by linarith [div_nonneg hv hu.le]) hr.le
  rw [show 1 + (v / u - 1) = v / u by ring, Real.div_rpow hv hu.le] at hl
  have hh := (le_div_iff₀ (Real.rpow_pos_of_pos hu r)).mp hl
  rw [Real.rpow_sub_one hu.ne']
  calc
    _ ≤ u ^ r - (1 + r * (v / u - 1)) * u ^ r := sub_le_sub_left hh _
    _ = _ := by field_simp; ring

private theorem oriented (hv : 0 ≤ v) (h : v ≤ u) (hr : 1 < r) :
    1920 * |u ^ r - v ^ r| ≤
      (factor r * |u - v|) ^ r + (u ^ r + v ^ r) := by
  have hu := hv.trans h
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv h (by linarith))),
    abs_of_nonneg (sub_nonneg.mpr h)]
  calc
    _ ≤ 1920 * (r * (u - v) * u ^ (r - 1)) :=
      mul_le_mul_of_nonneg_left (slope hv h hr) (by norm_num)
    _ = factor r * (u - v) * u ^ (r - 1) := by unfold factor; ring
    _ ≤ (factor r * (u - v)) ^ r + u ^ r :=
      young (mul_nonneg (factor_pos hr).le (sub_nonneg.mpr h)) hu hr.le
    _ ≤ _ := add_le_add_right (le_add_of_nonneg_right (Real.rpow_nonneg hv _)) _

theorem edge_estimate (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 1 < r) :
    1920 * |u ^ r - v ^ r| ≤
      (factor r * |u - v|) ^ r + (u ^ r + v ^ r) := by
  rcases le_total v u with h | h
  · exact oriented hv h hr
  · rw [abs_sub_comm, abs_sub_comm u v, add_comm (u ^ r)]
    exact oriented hu h hr

variable {V E : Type*} [Fintype V] [Fintype E] {g : Graph V E}

def power (r : ℝ) (g : Graph V E) (x : V → ℝ) := ∑ e, |grad g x e| ^ r

omit [Fintype V] in
theorem power_nonneg (g : Graph V E) (x : V → ℝ) (r : ℝ) : 0 ≤ power r g x :=
  sum_nonneg (fun _ _ ↦ by positivity)

theorem one_side (hg : Expands g) (hr : 1 < r) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : 2 * (support x).card ≤ Fintype.card V) :
    96 * (∑ i, x i ^ r) ≤ factor r ^ r * power r g x := by
  let y := fun i ↦ x i ^ r
  have h0 : 0 < r := by linarith
  have hy (i : V) : 0 ≤ y i := Real.rpow_nonneg (hx i) _
  have sub : support y ⊆ support x := by
    intro i hi
    apply (mem_support _ _).mpr
    by_contra hb
    have := (mem_support _ _).mp hi
    simp [y, le_antisymm (not_lt.mp hb) (hx i), Real.zero_rpow h0.ne'] at this
  have ha := coarea hg y hy (by have := card_le_card sub; omega)
  have he : 1920 * (∑ e, |grad g y e|) ≤
      factor r ^ r * power r g x + ∑ e, (y (g.src e) + y (g.dst e)) := by
    rw [power, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [← Real.mul_rpow (factor_pos hr).le (abs_nonneg _)]
    exact edge_estimate (hx _) (hx _) hr
  have hd := hg.degree y hy
  change 96 * (∑ i, y i) ≤ _
  linarith only [ha, he, hd]

omit [Fintype V] in
theorem cut_power (g : Graph V E) (z : V → ℝ) (c : ℝ) (hr : 1 < r) :
    power r g (fun i ↦ max (z i - c) 0) ≤ power r g z := by
  apply sum_le_sum
  intro e _
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
  unfold grad
  dsimp
  have t := abs_nonneg (z (g.src e) - z (g.dst e))
  have a := le_abs_self (z (g.src e) - z (g.dst e))
  have b := neg_le_abs (z (g.src e) - z (g.dst e))
  apply abs_le.mpr
  rcases le_total (z (g.src e) - c) 0 with h | h <;>
    rcases le_total (z (g.dst e) - c) 0 with k | k <;>
      simp only [max_eq_left, max_eq_right, h, k] <;> constructor <;> linarith

/-- The factor 48 is slack from bounding the two half-space gradients separately. -/
theorem sobolev [Nonempty V] (hg : Expands g) (hr : 1 < r) (z : V → ℝ) :
    ∃ c : ℝ, 48 * (∑ i, |z i - c| ^ r) ≤ factor r ^ r * power r g z := by
  obtain ⟨c, hp, hn⟩ := median z
  let p := fun i ↦ max (z i - c) 0
  let n := fun i ↦ max ((-z i) - (-c)) 0
  have hp' : 2 * (support p).card ≤ Fintype.card V := by
    simpa [support, p, lt_max_iff] using hp
  have hn' : 2 * (support n).card ≤ Fintype.card V := by
    simpa [support, n, lt_max_iff] using hn
  have hf := Real.rpow_nonneg (factor_pos hr).le r
  have h1 := (one_side hg hr p (fun _ ↦ le_max_right _ _) hp').trans
    (mul_le_mul_of_nonneg_left (cut_power g z c hr) hf)
  have h2 := (one_side hg hr n (fun _ ↦ le_max_right _ _) hn').trans
    (mul_le_mul_of_nonneg_left (cut_power g (fun i ↦ -z i) (-c) hr) hf)
  have he : power r g (fun i ↦ -z i) = power r g z := by
    apply sum_congr rfl
    intro e _
    rw [grad, grad]
    rw [neg_sub_neg, abs_sub_comm]
  rw [he] at h2
  have hs : (∑ i, |z i - c| ^ r) = (∑ i, p i ^ r) + (∑ i, n i ^ r) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hne : r ≠ 0 := by linarith
    simp only [p, n, neg_sub_neg]
    rcases le_total c (z i) with h | h
    · simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h), Real.zero_rpow hne]
    · simp [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h), Real.zero_rpow hne]
  refine ⟨c, ?_⟩
  rw [hs]
  linarith only [h1, h2]

end SuperlinearMcsp.Flow
