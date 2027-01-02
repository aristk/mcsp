/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.InitialRules
import SuperlinearMcsp.Labels
import SuperlinearMcsp.GroupingCharge
import SuperlinearMcsp.FinalLayer

/-!
# Initial parcels have input-independent lengths and a complete set of rule labels
-/

noncomputable section

namespace SuperlinearMcsp.FinalLayer

open RegularNetwork hiding copies
open RegularNetwork.Family InitialBundles PreparedInput LaterScale Trigger
open GraphPackets
open scoped Classical

variable {H₀ H J₀ c v K : ℕ}

def initialSize (H₀ H : ℕ) :=
  BundleRules.length (low H) + LoopRules.length (baseDegree H₀) (low H + 1)

def outside (H₀ H : ℕ) := Q H₀ H * (ScheduledRam.given H + index H₀ H)

theorem initial_labels {G : Repeated H₀ H} (B : Start G) :
    B.start.Labels (initialSize H₀ H) (3 * W H) (outside H₀ H) := by
  refine ⟨_,B.records,?_,B.start_local,fun i x ↦ (B.start_total i x).le⟩
  intro i x a
  obtain ⟨j,v⟩ := a
  change (BundleRules.payload (digits H₀ H) (Start.bits H₀ H x) G.block (j,v)).length =
    (BundleRules.payload (digits H₀ H) (Start.bits H₀ H []) G.block (j,v)).length
  rw [BundleRules.payload_length,BundleRules.payload_length]
  exact Fintype.sum_congr _ _ fun k ↦
    (BundleRules.block_length (digits H₀ H) G.shift _ _ _).trans
      (BundleRules.block_length (digits H₀ H) G.shift _ _ _).symm

def field (H : ℕ) := H.log2 + 3

theorem field_bound (H : ℕ) : U H * W H < 2 ^ field H := by
  unfold U W low field
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem initial_size (H₀ H : ℕ) :
    initialSize H₀ H ≤ (11 + LoopRules.length (baseDegree H₀) 1) * (field H + 1) := by
  rw [initialSize,Nat.add_mul]
  apply Nat.add_le_add
  · unfold BundleRules.length field low
    omega
  · exact (loop_charge _ _).trans (Nat.mul_le_mul_left _ (by unfold low field; omega))

end SuperlinearMcsp.FinalLayer
