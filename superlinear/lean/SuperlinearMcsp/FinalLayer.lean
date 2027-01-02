/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.FinalScale
import SuperlinearMcsp.InputFamily

/-!
# Shared fields in the repeated verifier graph

The semantic equality holds for all external bit strings with one set
of layouts. The fields bounded here are the variables of the second
sum in the compression lemma. Short records require a separate encoding.
-/

noncomputable section

namespace SuperlinearMcsp.FinalLayer

open RegularNetwork hiding copies
open RegularNetwork.Family InitialBundles PreparedInput LaterScale Trigger
open scoped Classical

variable {H₀ H J₀ c v : ℕ}

abbrev Values := WordRead.Bits → ZMod 2

structure Output (G : Repeated H₀ H) (c : ℕ) where
  V : Type
  E : Type
  [vertices : Fintype V]
  [edges : Fintype E]
  sums : Family Values V E (copies H) (baseDegree H₀)
  exactValue : sums.value = G.eval
  layouts : sums.count ≤ U H
  slots : sums.positions * 2^(bundle H₀ * stages H₀ H) = P H₀ H
  noLoop : sums.Open
  single : sums.Bound (U H * W H)
  total : ∀ i, (∑ e, sums.width i e) * 2^stages H₀ H ≤ c * P H₀ H * W H

attribute [instance] Output.vertices Output.edges

variable (G : Repeated H₀ H)

theorem compress (b : FirstScale.Fixed H₀) (hR : Restores (ZMod 2) H₀ J₀)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol Values v)
    (hc : room H₀ J₀ ≤ (c:ℝ)^Price.beta)
    (hs : D H₀ ^ stages H₀ H ≤ U H)
    (hm : (D H₀ ^ 34)^stages H₀ H * (W H + J₀) ≤ U H * W H) :
    Nonempty (Output G c) := by
  obtain ⟨B⟩ := initial G
  let A := Family.single B.graph B.widths (collect B.factors)
  have he : A.value = G.eval := by
    unfold A
    rw [single_value]
    funext x
    rw [Shape.eval_apply]
    exact (B.value x).symm
  have ha : A.positions = P H₀ H := Start.positions
  have hmk : A.Bound (W H) := fun _ ↦ B.width_le
  have hbk : A.EnergyBound (startEnergy H₀ (P H₀ H) (W H)) := by
    rw [← ha]
    exact fun i ↦ (A.shape i).width_energy (A.width i) (W H) (hmk i)
  have hb : 0 ≤ startEnergy H₀ (P H₀ H) (W H) := by unfold startEnergy; positivity
  obtain ⟨V,E,vi,ei,C,hC,hcC,hp,ho,hw,hbC⟩ :=
    Family.iterate b (hR.pi WordRead.Bits) A (stages H₀ H) (high_index H₀ H)
      (copies_pos H) hv hv' protocol hb hmk hbk
  have hn : A.count = 1 := Fintype.card_unit
  erw [hn,one_mul] at hcC
  erw [ha] at hp hbC
  exact ⟨V,E,C,hC.trans he,hcC.trans hs,hp,ho,
    fun i e ↦ (hw i e).trans hm,shared_bound C (scale_below b H) hc hbC⟩

theorem eventual (b : FirstScale.Fixed H₀) (hR : Restores (ZMod 2) H₀ J₀)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol Values v) :
    ∃ c N : ℕ, 1 ≤ c ∧ ∀ H, N ≤ H →
      ∀ G : Repeated H₀ H, Nonempty (Output G c) := by
  obtain ⟨c,hc,he⟩ := limit_constant H₀ J₀
  obtain ⟨N,hN⟩ := final_bounds b J₀
  exact ⟨c,N,hc,fun H hh G ↦ compress G b hR hv hv' protocol he (hN H hh).1 (hN H hh).2⟩

end SuperlinearMcsp.FinalLayer
