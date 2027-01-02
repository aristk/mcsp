/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Minimum
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# An acyclic balancing flow with dimension-independent power cost

Differentiate the dual objective in every direction. Testing one coordinate
at a time gives the divergence, including parallel edges and loops. A positive
flow follows strictly decreasing potential.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

variable {V E : Type*} {r β : ℝ} {g : Graph V E}

def current (r : ℝ) (g : Graph V E) (z : V → ℝ) (e : E) :=
  |grad g z e| ^ (r - 2) * grad g z e

def step (z h : V → ℝ) (t : ℝ) (i : V) := z i + t * h i

theorem step_deriv (z h : V → ℝ) (i : V) :
    HasDerivAt (fun t ↦ step z h t i) (h i) 0 := by
  simpa only [step, id, one_mul] using
    (((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (z i))

theorem edge_deriv (hr : 1 < r) (g : Graph V E) (z h : V → ℝ) (e : E) :
    HasDerivAt (fun t ↦ |grad g (step z h t) e| ^ r) (r * (current r g z e * grad g h e)) 0 := by
  have hd : HasDerivAt (fun t ↦ grad g (step z h t) e) (grad g h e) 0 :=
    (step_deriv z h (g.src e)).fun_sub (step_deriv z h (g.dst e))
  let f := fun t ↦ grad g (step z h t) e
  have he : f 0 = grad g z e := by simp [f, step, grad]
  have hc := (hasDerivAt_abs_rpow (f 0) hr).comp (h := f) 0 hd
  rw [he] at hc
  change HasDerivAt ((fun x : ℝ ↦ |x| ^ r) ∘ f) _ _
  exact hc.congr_deriv (by simp only [current, mul_assoc])

variable [Fintype V] [Fintype E]

theorem objective_deriv (hr : 1 < r) (g : Graph V E) (a z h : V → ℝ) :
    HasDerivAt (fun t ↦ objective r g a (step z h t))
      (r * ((∑ e, current r g z e * grad g h e) - pairing a h)) 0 := by
  have hp : HasDerivAt (fun t ↦ power r g (step z h t))
      (∑ e, r * (current r g z e * grad g h e)) 0 :=
    HasDerivAt.fun_sum (A := fun e t ↦ |grad g (step z h t) e| ^ r)
      (fun e _ ↦ edge_deriv hr g z h e)
  have he : HasDerivAt (fun t ↦ pairing a (step z h t)) (pairing a h) 0 :=
    HasDerivAt.fun_sum (A := fun i t ↦ step z h t i * balance a i)
      (fun i _ ↦ (step_deriv z h i).mul_const (balance a i))
  rw [← mul_sum] at hp
  rw [mul_sub]
  exact hp.fun_sub (he.const_mul r)

theorem stationary (hr : 1 < r) {a z : V → ℝ}
    (hmin : ∀ x, objective r g a z ≤ objective r g a x) (h : V → ℝ) :
    (∑ e, current r g z e * grad g h e) = pairing a h := by
  have hl : IsLocalMin (fun t ↦ objective r g a (step z h t)) 0 := by
    refine IsMinOn.isLocalMin (s := Set.univ) (isMinOn_univ_iff.mpr ?_) Filter.univ_mem
    intro t
    rw [show step z h 0 = z by funext i; simp [step]]
    exact hmin _
  have hx := hl.hasDerivAt_eq_zero (objective_deriv hr g a z h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (by linarith))

def divergence (g : Graph V E) (f : E → ℝ) (i : V) :=
  (∑ e, if g.src e = i then f e else 0) - (∑ e, if g.dst e = i then f e else 0)

theorem outflow (hr : 1 < r) {a z : V → ℝ}
    (hmin : ∀ x, objective r g a z ≤ objective r g a x) (i : V) :
    divergence g (current r g z) i = balance a i := by
  have h := stationary hr hmin (fun j ↦ if j = i then 1 else 0)
  simpa [grad, pairing, mul_sub, sum_sub_distrib, divergence, mul_ite, ite_mul] using h

omit [Fintype V] [Fintype E] in
theorem current_cost (hp : Powers r β) (g : Graph V E) (z : V → ℝ) (e : E) :
    |current r g z e| ^ β = |grad g z e| ^ r := by
  have hr : r ≠ 0 := by linarith only [hp.hr]
  have hb : β ≠ 0 := by linarith only [hp.hb]
  by_cases h : grad g z e = 0
  · simp [current, h, Real.zero_rpow hr, Real.zero_rpow hb]
  rw [current, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_add_one (abs_ne_zero.mpr h), show r - 2 + 1 = r - 1 by ring,
    ← Real.rpow_mul (abs_nonneg _), hp.mul]

omit [Fintype V] [Fintype E] in
theorem downhill (g : Graph V E) (z : V → ℝ) (r : ℝ) (e : E) :
    (0 < current r g z e → z (g.dst e) < z (g.src e)) ∧
    (current r g z e < 0 → z (g.src e) < z (g.dst e)) := by
  have hn := Real.rpow_nonneg (abs_nonneg (grad g z e)) (r - 2)
  constructor
  · intro h
    by_contra hb
    exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (not_lt.mp hb)))) h
  · intro h
    by_contra hb
    exact (not_lt.mpr (mul_nonneg hn (sub_nonneg.mpr (not_lt.mp hb)))) h

/-- The flow estimate of §12.2, with a potential witnessing acyclicity. -/
theorem exists_flow [Nonempty V] (hg : Expands g) (hp : Powers r β) {a : V → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    ∃ (f : E → ℝ) (z : V → ℝ),
      (∀ i, divergence g f i = a i - mean a) ∧
      (∀ e, (0 < f e → z (g.dst e) < z (g.src e)) ∧
        (f e < 0 → z (g.src e) < z (g.dst e))) ∧
      (∑ e, |f e| ^ β) ≤ 2 * (2 * r * (1920 * r)) ^ β * (∑ i, a i ^ β) := by
  obtain ⟨z, hz, hmin⟩ := minimum hg hp ha
  refine ⟨current r g z, z, outflow hp.hr hmin, downhill g z r, ?_⟩
  simp only [current_cost hp]
  exact potential_bound hg hp ha hz

end SuperlinearMcsp.Flow
