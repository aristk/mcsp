/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.FinalCharge
import SuperlinearMcsp.PacketDescription

/-!
# From a common program for each restoration to a common table for the final graph
-/

noncomputable section

namespace SuperlinearMcsp.FinalLayer

open RegularNetwork hiding copies
open RegularNetwork.Family InitialBundles PreparedInput LaterScale Trigger
open GraphPackets
open scoped Classical

variable {H₀ H J₀ c v K : ℕ}

variable (G : Repeated H₀ H)

def WithTable (c : ℕ) : Prop :=
  ∃ (B : Output G c) (L : Type) (r : Rules B.sums L (U H)), External B r ∧ Fintype.card B.sums.Term ≤ 2 ^ P H₀ H

/-- No width, address or layout choices need to be added to the binary tape. -/
def WithTape (c : ℕ) : Prop :=
  ∃ (B : Output G c) (L : Type) (r : Rules B.sums L (U H)), External B r ∧
    ∃ M : ℕ, M + B.sums.positions ≤ P H₀ H ∧ Nonempty (B.sums.Term ≃ (Fin M → Bool))

theorem WithTape.toTable {G : Repeated H₀ H} (h : WithTape G c) : WithTable G c := by
  obtain ⟨B,L,r,he,M,hm,⟨e⟩⟩ := h
  refine ⟨B,L,r,he,?_⟩
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem with_tape (f : FirstScale.Fixed H₀) (hR : CodedRestore 2 H₀ J₀ K)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol (ZMod 2) v)
    (hc : room H₀ J₀ ≤ (c:ℝ)^Price.beta)
    (hs : D H₀ ^ stages H₀ H ≤ U H)
    (hm : (D H₀ ^ 34)^stages H₀ H * (W H + J₀) ≤ U H * W H)
    (hl : labelBudget H₀ K (field H) (initialSize H₀ H) (stages H₀ H) ≤ U H)
    (ha : D H₀ ^ stages H₀ H * (3 * W H) ≤ U H * W H) : WithTape G c := by
  obtain ⟨B⟩ := initial G
  let A := B.start
  have hp : A.positions = P H₀ H := Start.positions
  have hbk : A.EnergyBound (startEnergy H₀ (P H₀ H) (W H)) := by
    rw [← hp]
    exact fun i ↦ (A.shape i).width_energy (A.width i) (W H) (B.start_width i)
  have hb : 0 ≤ startEnergy H₀ (P H₀ H) (W H) := by unfold startEnergy; positivity
  obtain ⟨V,E,vi,ei,C,hC,hcC,hpC,ho,hw,hbC,hr,ht⟩ :=
    Family.iterate_labeled f hR A (stages H₀ H) (high_index H₀ H)
      (copies_pos H) hv hv' protocol hb B.start_width hbk (initial_labels B)
      (lt_of_le_of_lt hm (field_bound H)) (lt_of_le_of_lt ha (field_bound H))
  have hn : A.count = 1 := Fintype.card_unit
  erw [hn,one_mul] at hcC
  erw [hp] at hpC hbC
  let Y : Output G c := ⟨V,E,C,hC.trans B.start_value,hcC.trans hs,hpC,ho,
    fun i e ↦ (hw i e).trans hm,shared_bound C (scale_below f H) hc hbC⟩
  obtain ⟨L,r,hr'⟩ := hr.mono hl ha le_rfl
  refine ⟨Y,L,r,⟨hr'.each,hr'.total⟩,?_⟩
  rw [← hp]
  exact Extends.from_unit ht

theorem with_table (f : FirstScale.Fixed H₀) (hR : CodedRestore 2 H₀ J₀ K)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol (ZMod 2) v)
    (hc : room H₀ J₀ ≤ (c:ℝ)^Price.beta)
    (hs : D H₀ ^ stages H₀ H ≤ U H)
    (hm : (D H₀ ^ 34)^stages H₀ H * (W H + J₀) ≤ U H * W H)
    (hl : labelBudget H₀ K (field H) (initialSize H₀ H) (stages H₀ H) ≤ U H)
    (ha : D H₀ ^ stages H₀ H * (3 * W H) ≤ U H * W H) : WithTable G c :=
  (with_tape G f hR hv hv' protocol hc hs hm hl ha).toTable

theorem tapes (f : FirstScale.Fixed H₀) (hR : CodedRestore 2 H₀ J₀ K)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol (ZMod 2) v) :
    ∃ c N : ℕ, 1 ≤ c ∧ ∀ H, N ≤ H →
      ∀ G : Repeated H₀ H, WithTape G c := by
  obtain ⟨c,hc,he⟩ := limit_constant H₀ J₀
  obtain ⟨N,hN⟩ := final_bounds f J₀
  obtain ⟨M,hM⟩ := label_limits f K
  refine ⟨c,max N M,hc,?_⟩
  intro H hh G
  obtain ⟨hn,hm⟩ := max_le_iff.mp hh
  exact with_tape G f hR hv hv' protocol he (hN H hn).1 (hN H hn).2 (hM H hm).1 (hM H hm).2

theorem tables (f : FirstScale.Fixed H₀) (hR : CodedRestore 2 H₀ J₀ K)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol (ZMod 2) v) :
    ∃ c N : ℕ, 1 ≤ c ∧ ∀ H, N ≤ H →
      ∀ G : Repeated H₀ H, WithTable G c := by
  obtain ⟨c,N,hc,h⟩ := tapes f hR hv hv' protocol
  exact ⟨c,N,hc,fun H hH G ↦ (h H hH G).toTable⟩

end SuperlinearMcsp.FinalLayer
