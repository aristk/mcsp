/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Inline

set_option linter.unusedSectionVars false

/-!
# `StepLemma` from the minimal-plan statement

The dispatcher only has to treat *minimal* plans on a nonempty cell whose output is not affine.
Here the given plan is replaced by a minimal one of no larger price, and the fragment is carried
back.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fragments only depend on the price of the plan they start from. -/
theorem Frag.mono_price {φ : (ι → Bool) → Bool} {E : System ι} {c : ℤ} {P P0 : Plan ι}
    (h : Frag φ P0 E c) (hle : P0.price ≤ P.price) : Frag φ P E c := by
  induction h with
  | stop hc P' hv hcomp hp =>
    refine Frag.stop hc P' hv hcomp ?_
    have : (P0.price : ℤ) ≤ P.price := by exact_mod_cast hle
    linarith
  | ask a d hd hvar h0 h1 ih0 ih1 => exact Frag.ask a d hd hvar ih0 ih1

/-- Two valid plans for the same function on a cell are final together. -/
theorem Plan.final_transfer {φ : (ι → Bool) → Bool} {E : System ι} {P Q : Plan ι}
    (hP : P.Valid) (hcP : P.Computes E φ) (hcQ : Q.Computes E φ) (hF : P.Final E) :
    Q.Final E := by
  obtain ⟨a, c, h⟩ := hF
  refine ⟨a, c, fun X hX v hv => ?_⟩
  obtain ⟨w, hw⟩ := Plan.exists_holds hP X
  rw [hcQ X hX v hv, ← hcP X hX w hw]
  exact h X hX w hw

/-- On an empty cell every plan is final. -/
theorem Plan.final_of_empty {E : System ι} (P : Plan ι) (h : ¬ ∃ X, InCell E X) :
    P.Final E :=
  ⟨⟨fun _ => 0, 0⟩, false, fun X hX _ _ => absurd ⟨X, hX⟩ h⟩

/-- The statement the dispatcher has to prove. -/
def MinimalStep (φ : (ι → Bool) → Bool) : Prop :=
  ∀ (E : System ι) (P : Plan ι), Minimal E φ P → (∃ X, InCell E X) → ¬ P.Final E →
    Frag φ P E 0

theorem stepLemma_of_minimal {φ : (ι → Bool) → Bool} (H : MinimalStep φ) : StepLemma φ := by
  intro E P hv hc hnf
  obtain ⟨P0, hM, hle⟩ := exists_minimal E φ P hv hc
  have hne : ∃ X, InCell E X := by
    by_contra h
    exact hnf (P.final_of_empty h)
  have hnf0 : ¬ P0.Final E := fun hF0 =>
    hnf (Plan.final_transfer hM.1 hM.2.1 hc hF0)
  exact (H E P0 hM hne hnf0).mono_price hle

/-- Passing to the inlined plan: only a statement about plans without readers of copies is
needed. -/
theorem minimalStep_of_inl {φ : (ι → Bool) → Bool}
    (H : ∀ (E : System ι) (P : Plan ι), Minimal E φ P → (∃ X, InCell E X) → ¬ P.Final E →
      (∀ k < P.len, ∀ z, (P.node k).Uses z → (P.node z).isLit = false) → Frag φ P E 0) :
    MinimalStep φ := by
  intro E P hM hne hnf
  have hF : ¬ P.inl.Final E := fun hF' =>
    hnf (Plan.final_transfer (inl_valid hM.1) (inl_computes hM.1 hM.2.1) hM.2.1 hF')
  exact (H E P.inl (inl_minimal hM) hne hF
    (fun k hk z hz => inl_no_lit_reader hM.1 hk hz)).of_inl

end DenseMcsp
