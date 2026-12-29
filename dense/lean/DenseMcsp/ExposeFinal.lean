/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeAnd
import DenseMcsp.Reduction
import DenseMcsp.Assembly
import DenseMcsp.Statements

set_option linter.unusedSectionVars false

/-!
# The dispatcher (twenty-first part)

Normalize, find the chosen gate and apply the case that matches it. This proves `MinimalStep`
and hence `StepLemma`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A minimal plan with a non-affine output on a nonempty cell has a fragment. -/
theorem dispatch {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι} (hM : Minimal E φ P)
    (hne : ∃ X, InCell E X) (hnf : ¬ P.Final E) : Frag φ P E 0 := by
  obtain ⟨P', hM', -, -, -, -, hz, hnr, -, -, -, hfrag⟩ := normalize hM
  refine hfrag 0 ?_
  have hnf' : ¬ P'.Final E := fun hF => hnf (Plan.final_transfer hM'.1 hM'.2.1 hM.2.1 hF)
  obtain ⟨k, hk, hs, hmin⟩ := exists_chosen hM' hnf'
  rcases hs with ⟨op, a, f, hkn⟩ | ⟨op, u, w, hkn, hspec⟩
  · obtain ⟨p, s, rfl⟩ := hM'.priv_arg hk hkn
    exact dispatch_priv hM' hne hz hnr hk (Or.inl ⟨op, _, f, hkn⟩) hmin hkn
  · obtain ⟨p, q, s, t, rfl, rfl, hpq⟩ := hM'.gate_args hk hkn
    have hspec' : Special P' k := Or.inr ⟨op, _, _, hkn, hspec⟩
    rcases hspec with hand | ⟨hx, hnone⟩
    · exact dispatch_and hM' hne hnf' hz hnr hk hspec' hmin hkn hand hpq
    · have : ∃ r₁ < P'.len, ∃ r₂ < P'.len, (P'.node r₁).Uses k ∧ (P'.node r₂).Uses k ∧
          r₁ ≠ r₂ := by
        by_contra h
        apply hnone
        intro j₁ h₁ j₂ h₂ u₁ u₂
        by_contra hne'
        exact h ⟨j₁, h₁, j₂, h₂, u₁, u₂, hne'⟩
      obtain ⟨r₁, hr₁, r₂, hr₂, hu₁, hu₂, h12⟩ := this
      exact dispatch_xor hM' hne hz hnr hk hspec' hmin hkn hx hpq hr₁ hr₂ h12 hu₁ hu₂

/-- The dispatcher: `MinimalStep`. -/
theorem minimalStep (φ : (ι → Bool) → Bool) : MinimalStep φ :=
  fun _ _ hM hne hnf => dispatch hM hne hnf

/-- `StepLemma` for every function. -/
theorem stepLemma (φ : (ι → Bool) → Bool) : StepLemma φ :=
  stepLemma_of_minimal (minimalStep φ)

/-- Theorem 2 of the paper, unconditionally. -/
theorem exactTree : ExactTree :=
  exactTree_of_step fun _ T => stepLemma T.eval

end DenseMcsp
