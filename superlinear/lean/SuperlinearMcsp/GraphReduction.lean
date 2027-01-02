/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PreparedInput
import SuperlinearMcsp.AddPrepares
import SuperlinearMcsp.LocalMemory

/-!
# Reduction to a description of repeated graphs and its bounded evaluator

The same evaluator works for every valid plan at the given length.
Its state, instruction circuit and rate bound are fixed before the
later test and its verifier graph. The graph-to-plan transformation
does not receive the program or any RAM execution as an argument.
-/

namespace SuperlinearMcsp.GraphReduction

open FirstScale PreparedInput LaterScale VerifierGraph
open VerifierSize (rate wordSize)

abbrev Languages := ℕ → ℕ → ℕ → ℕ → Language

def Compression (L : Languages) :=
  ∀ H₀, FirstScale.Fixed H₀ → ∃ d c N, ∀ H, N ≤ H →
    Compresses H₀ H d c (L H₀ H d c)

def Implementation (L : Languages) :=
  ∀ H₀, FirstScale.Fixed H₀ → ∀ d c, ∃ C k N, 8 ≤ C ∧ 1 ≤ k ∧
    ∀ H, N ≤ H → ∃ M : Machine H (rate C k H), Implements H₀ d c (L H₀ H d c) M

variable {H₀ H C k : ℕ}

theorem replay {s : ℕ} (hs : 0 < s) (ℓ b : ℕ) :
    ∃ r : LocalVerifier.Replay ℓ s b, (∀ h : 0 < s, LocalVerifier.Exact r h) ∧
      LocalVerifier.ReplayCost r (VerifierSize.replay ℓ s b) := by
  cases s with
  | zero => omega
  | succ s =>
    refine ⟨LocalMemory.localReplay,fun hp v ↦ ?_,LocalMemory.localReplay_check ℓ s b⟩
    rw [ThreeStage.increasing_iff]
    exact LocalMemory.localReplayAll_iff ℓ s b v

theorem memory_ready (ℓ : ℕ) (hh : 4 ≤ H) : memory ℓ H :=
  replay (VerifierPanel.nonzero hh) _ _

theorem graph (hs : Ready H₀ H C k)
    (machine : Machine H (rate C k H))
    (test : TwoScales.Test H (Reserve.budget (Trigger.denominator H₀) H)) :
    ∃ G : Repeated H₀ H, Equivalent machine.program machine.start G :=
  VerifierGraph.compile machine test hs.large hs.room hs.rate hs.price
    (WordOps.addWord_prepares _) (memory_ready _ hs.large)

theorem later {L : Languages} (hc : Compression L) (hp : Implementation L) : Reserve.Later := by
  intro H₀ h
  obtain ⟨b⟩ := FirstScale.prepare h
  obtain ⟨d,c,N,hN⟩ := hc H₀ b
  obtain ⟨C,k,M,hC,hk,hM⟩ := hp H₀ b d c
  obtain ⟨B,hB⟩ := PreparedInput.capacity b d c
  obtain ⟨S,hS⟩ := LaterScale.eventual b hC hk
  refine ⟨N+M+B+S,?_⟩
  rintro H hh ⟨test⟩
  have hs := hS H (by omega)
  obtain ⟨machine,hi⟩ := hM H (by omega)
  obtain ⟨G,hG⟩ := graph hs machine test
  exact PreparedInput.incompatible hs.large hs.room (hB H (by omega)) hi (hN H (by omega)) hG

theorem reduction {L : Languages} (hc : Compression L) (hp : Implementation L) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → Selection.sigmaDenominator j = d) ∧
      ParityProbe.Conclusions d :=
  Reserve.conditional (later hc hp)

theorem sparse {L : Languages} (hc : Compression L) (hp : Implementation L) :
    Claims.Sparse := by
  obtain ⟨d,_,hd,_,hs,_,_⟩ := reduction hc hp
  exact hs.ordinary_sparse (by positivity)

theorem main {L : Languages} (hc : Compression L) (hp : Implementation L) :
    Claims.Uniform ∧ Claims.Fixed := by
  obtain ⟨d,_,hd,_,_,hu,hf⟩ := reduction hc hp
  have h : 0 < (d : ℝ)⁻¹ := by positivity
  exact ⟨⟨_,h,hu⟩,⟨_,h,hf⟩⟩

end SuperlinearMcsp.GraphReduction
