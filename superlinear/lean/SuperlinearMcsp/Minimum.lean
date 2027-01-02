/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Potential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact

/-!
# Attainment of the minimum on potentials

The objective is unchanged under translation. The Sobolev inequality bounds
one translate of every potential of nonpositive objective in a common compact
box. The zero potential belongs to the box.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset

variable {V E : Type*} [Fintype V] [Fintype E] {r β : ℝ} {g : Graph V E}

theorem continuous_objective (g : Graph V E) (a : V → ℝ) (hr : 1 < r) :
    Continuous (objective r g a) := by
  unfold objective power pairing grad
  apply Continuous.sub
  · apply continuous_finsetSum
    intro e _
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ r)).comp
      (((continuous_apply (g.src e)).sub (continuous_apply (g.dst e))).abs)
  · apply Continuous.mul continuous_const
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply i).mul continuous_const

theorem zero_value (g : Graph V E) (a : V → ℝ) (hr : 1 < r) :
    objective r g a (fun _ ↦ 0) = 0 := by
  have hr' : r ≠ 0 := by linarith
  simp [objective, power, grad, pairing, Real.zero_rpow hr']

variable [Nonempty V]

theorem invariant (g : Graph V E) (a z : V → ℝ) (c r : ℝ) :
    objective r g a (fun i ↦ z i - c) = objective r g a z := by
  simp [objective, translate, power, grad]

theorem minimum (hg : Expands g) (hp : Powers r β) {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∃ z, objective r g a z ≤ 0 ∧ ∀ x, objective r g a z ≤ objective r g a x := by
  have hf := factor_pos hp.hr
  have hr : 0 < r := by linarith only [hp.hr]
  have hB : 0 ≤ budget r β a := by
    have := volume_nonneg ha β
    unfold budget
    positivity
  let R := (factor r ^ r * budget r β a) ^ r⁻¹
  have hR : 0 ≤ R := by unfold R; positivity
  let box := Set.Icc (fun _ : V ↦ -R) (fun _ : V ↦ R)
  have hz : (fun _ : V ↦ (0 : ℝ)) ∈ box := ⟨fun _ ↦ neg_nonpos.mpr hR, fun _ ↦ hR⟩
  have hs : IsCompact box := isCompact_Icc
  obtain ⟨z, _, hmin⟩ := hs.exists_isMinOn ⟨_, hz⟩ (continuous_objective g a hp.hr).continuousOn
  have hz' : objective r g a z ≤ 0 :=
    (hmin hz).trans (zero_value g a hp.hr).le
  refine ⟨z, hz', ?_⟩
  intro x
  by_cases hx : objective r g a x ≤ 0
  · obtain ⟨c, hc⟩ := sobolev hg hp.hr x
    have he := potential_bound hg hp ha hx
    have hxe := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hf.le r)
    have hbound (i : V) : |x i - c| ≤ R := by
      apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) hr).mpr
      have hh : |x i - c| ^ r ≤ ∑ j, |x j - c| ^ r :=
        single_le_sum (f := fun j ↦ |x j - c| ^ r) (fun _ _ ↦ by positivity) (mem_univ i)
      linarith only [hc, hxe, hh, Real.rpow_nonneg (abs_nonneg (x i - c)) r]
    have hb : (fun i ↦ x i - c) ∈ box :=
      ⟨fun i ↦ (abs_le.mp (hbound i)).1, fun i ↦ (abs_le.mp (hbound i)).2⟩
    exact (hmin hb).trans (invariant g a x c r).le
  · exact hz'.trans (not_le.mp hx).le

end SuperlinearMcsp.Flow
