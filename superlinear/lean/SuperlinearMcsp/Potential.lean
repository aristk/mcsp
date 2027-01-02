/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Sobolev
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# An a priori bound for the balancing potential

The dual functional is the r-power of the gradient minus r times the pairing
with the excess load. Its nonpositive sublevel has a uniform gradient bound.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset

structure Powers (r β : ℝ) : Prop where
  hr : 1 < r
  hb : 1 ≤ β
  mul : (r - 1) * β = r

variable {V E : Type*} {r β : ℝ}

theorem dual_young (hp : Powers r β) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * y ≤ x ^ r + y ^ β := by
  have he : (β - 1) * (r - 1) = 1 := by linarith only [hp.mul]
  have he' : (β - 1) * r = β := by linarith only [hp.mul]
  have h := young hx (Real.rpow_nonneg hy (β - 1)) hp.hr.le
  rwa [← Real.rpow_mul hy, ← Real.rpow_mul hy, he, he', Real.rpow_one] at h

theorem point (hp : Powers r β) (z b : ℝ) :
    2 * r * (z * b) ≤ (|z| / factor r) ^ r + (2 * r * factor r) ^ β * |b| ^ β := by
  have hr : 0 < r := by linarith only [hp.hr]
  have hf := factor_pos hp.hr
  calc
    _ ≤ 2 * r * |z * b| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ = |z| / factor r * (2 * r * factor r * |b|) := by
      rw [abs_mul]
      field_simp
    _ ≤ (|z| / factor r) ^ r + (2 * r * factor r * |b|) ^ β :=
      dual_young hp (by positivity) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 2 * r * factor r) (abs_nonneg _)]

variable [Fintype V]

def mean (a : V → ℝ) := (Fintype.card V : ℝ)⁻¹ * (∑ i, a i)

def balance (a : V → ℝ) (i : V) := a i - mean a

def volume (β : ℝ) (a : V → ℝ) := ∑ i, a i ^ β

def pairing (a z : V → ℝ) := ∑ i, z i * balance a i

theorem mean_nonneg {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) : 0 ≤ mean a :=
  mul_nonneg (by positivity) (sum_nonneg (fun i _ ↦ ha i))

theorem volume_nonneg {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) (β : ℝ) : 0 ≤ volume β a :=
  sum_nonneg (fun i _ ↦ Real.rpow_nonneg (ha i) β)

variable [Nonempty V]

theorem total (a : V → ℝ) : (∑ i, balance a i) = 0 := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hn := hcard.ne'
  simp only [balance, sum_sub_distrib, mean, sum_const, card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul, sub_self]

theorem translate (a z : V → ℝ) (c : ℝ) : pairing a (fun i ↦ z i - c) = pairing a z := by
  simp only [pairing, sub_mul, sum_sub_distrib, ← mul_sum, total, mul_zero, sub_zero]

theorem mean_power {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : 1 ≤ β) :
    (Fintype.card V : ℝ) * mean a ^ β ≤ volume β a := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hn := hcard.ne'
  have hw : (∑ _i : V, (Fintype.card V : ℝ)⁻¹) = 1 := by
    simp [hn]
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ
    (fun _ ↦ (Fintype.card V : ℝ)⁻¹) a (by intros; positivity) hw (fun i _ ↦ ha i) hb
  rw [← mul_sum, ← mul_sum] at h
  exact (le_inv_mul_iff₀ (by positivity : 0 < (Fintype.card V : ℝ))).mp h

theorem centered_power {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : 1 ≤ β) :
    (∑ i, |balance a i| ^ β) ≤ 2 * volume β a := by
  have hm := mean_nonneg ha
  have hp : 0 ≤ β := by linarith
  calc
    _ ≤ ∑ i, (a i ^ β + mean a ^ β) := by
      apply sum_le_sum
      intro i _
      unfold balance
      rcases le_total (mean a) (a i) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact le_trans (Real.rpow_le_rpow (sub_nonneg.mpr h) (sub_le_self _ hm) hp)
          (le_add_of_nonneg_right (by positivity))
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        exact le_trans (Real.rpow_le_rpow (sub_nonneg.mpr h) (sub_le_self _ (ha i)) hp)
          (le_add_of_nonneg_left (Real.rpow_nonneg (ha i) _))
    _ = volume β a + (Fintype.card V : ℝ) * mean a ^ β := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, volume]
    _ ≤ _ := by linarith only [mean_power ha hb]

variable [Fintype E] {g : Graph V E}

def objective (r : ℝ) (g : Graph V E) (a z : V → ℝ) :=
  power r g z - r * pairing a z

def budget (r β : ℝ) (a : V → ℝ) := 2 * (2 * r * factor r) ^ β * volume β a

theorem potential_bound (hg : Expands g) (hp : Powers r β) {a z : V → ℝ}
    (ha : ∀ i, 0 ≤ a i) (h : objective r g a z ≤ 0) :
    power r g z ≤ budget r β a := by
  obtain ⟨c, hc⟩ := sobolev hg hp.hr z
  have hf := factor_pos hp.hr
  have hr : 0 < r := by linarith only [hp.hr]
  have hs : (∑ i, (|z i - c| / factor r) ^ r) ≤ power r g z := by
    have hu : 0 ≤ ∑ i, |z i - c| ^ r := sum_nonneg (fun _ _ ↦ by positivity)
    simp only [Real.div_rpow (abs_nonneg _) hf.le]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [hu, hc]
  have hm : 2 * r * pairing a z ≤ (∑ i, (|z i - c| / factor r) ^ r) +
      (2 * r * factor r) ^ β * ∑ i, |balance a i| ^ β := by
    rw [← translate a z c, pairing, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ ↦ point hp (z i - c) (balance a i))
  have hk := mul_le_mul_of_nonneg_left (centered_power ha hp.hb)
    (show 0 ≤ (2 * r * factor r) ^ β by positivity)
  unfold objective at h
  unfold budget
  linarith only [h, hs, hm, hk]

end SuperlinearMcsp.Flow
