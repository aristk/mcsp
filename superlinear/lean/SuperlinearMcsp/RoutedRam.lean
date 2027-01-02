/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockVerifier
import SuperlinearMcsp.AccessRelay
import SuperlinearMcsp.FactorParity
import SuperlinearMcsp.PrimeScale
import SuperlinearMcsp.TwoScales

/-!
# The RAM verifier using the second routing test

Each of the three stages uses 65 instances per block. The test can be
specified either by its gate trace or by the product of its local factors.
The auxiliary assignments are summed independently for each instance.
-/

noncomputable section

namespace SuperlinearMcsp.ScheduledRam

open Execution ChoiceTape BoundedRam WordRead ThreeStage Router
open PrimeScale TwoScales FactorNet
open scoped Classical

variable {σ : Type} [Fintype σ] {H ℓ a cap : ℕ} {R T : Type} [CommRing R] [Fintype T]

set_option synthInstance.maxSize 1024

variable (p : Code σ) (s : State σ) (x : Fin (2^ℓ * given H) → Bool)
  (hH : 4 ≤ H) (hℓ : 2*ℓ+1 ≤ H)

def routedTotal (a : ℕ) (F : Instance H → T → R) : R :=
  ∑ z : Guesses H (2^ℓ) a, ∑ r : Starts (2^ℓ) σ, ∑ c : Copies ℓ (State σ),
    if Wiring (2^a) (clip a (a+1) p) 1 s (rowOf z) r c then
      AccessSlices.count 16 F (doubled (by omega))
        (slots (H := H) (ℓ := ℓ) (by omega) (by omega)) (keys p x z hH r)
        (accepting (r (Fin.last _))) else 0

theorem routedTotal_eq (ha : a+1 ≤ 16*H) {F : Instance H → T → R} (hf : ShiftLeg.Exact F) :
    routedTotal p s x hH hℓ a F = (total p s x hH hℓ a : R) := by
  simp only [routedTotal, AccessSlices.count_eq hf (by omega : 0 < H) ha, total, contribution,
    internal, Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

def assembled (F : Instance H → T → R) : R :=
  routedTotal p (.halt true) x hH hℓ (wordWidth (wordIndex H)) F +
    routedTotal p s x hH hℓ (wordWidth (wordIndex H)) F

theorem assembled_eq {F : Instance H → T → R} (hf : ShiftLeg.Exact F) :
    assembled p s x hH hℓ F =
      (SelfApplication.checked p s H (wordIndex H) (2^ℓ) (List.ofFn x) : R) := by
  obtain ⟨_,hl,hu⟩ := rounded (H := H) (by omega)
  rw [assembled,routedTotal_eq _ _ _ _ _ hu hf,routedTotal_eq _ _ _ _ _ hu hf,← Nat.cast_add,
    verifier _ _ _ _ _ (by omega)]

theorem with_trace (t : Test H cap) :
    assembled p s x hH hℓ (TestField.trace t.circuit) =
      (SelfApplication.checked p s H (wordIndex H) (2^ℓ) (List.ofFn x) : ZMod 2) :=
  assembled_eq _ _ _ _ _ t.exact

/-- The factor graph depends only on the short circuit. All input lengths,
programs and state types satisfying these bounds can use the same graph. -/
theorem with_graph (t : Test H cap) :
    ∃ D : Net (Fin (inputs H)) (ZMod 2),
      D.order ≤ 4*cap+2 ∧ D.width ≤ 5*cap+2 ∧
      ∀ (ℓ : ℕ) (hH : 4 ≤ H) (hℓ : 2*ℓ+1 ≤ H) (σ : Type) [Fintype σ]
        (p : Code σ) (s : State σ) (x : Fin (2^ℓ * given H) → Bool),
        assembled p s x hH hℓ (routerWeight D) =
          (SelfApplication.checked p s H (wordIndex H) (2^ℓ) (List.ofFn x) : ZMod 2) := by
  obtain ⟨D,hd,hw,hf⟩ := FactorNet.network t.feasible
  exact ⟨D,hd,hw,fun _ _ _ _ _ _ _ _ ↦ assembled_eq _ _ _ _ _ hf⟩

theorem calls (ℓ : ℕ) :
    3 * Fintype.card (Word ℓ) * Fintype.card (AccessSlices.Lane 16) = 195 * 2^ℓ := by
  rw [AccessSlices.lanes,Fintype.card_fin]
  omega

end SuperlinearMcsp.ScheduledRam
