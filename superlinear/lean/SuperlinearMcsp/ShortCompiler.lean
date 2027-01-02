/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RowCompiler
import SuperlinearMcsp.SortBudget

/-!
# The gate reduction with three elementary circuit interfaces

Only the encoder is allowed to require sufficiently large words.
The collector input includes the flags and all payloads. Its output
must be deterministic even on sets that violate the size promise.
-/

noncomputable section

namespace SuperlinearMcsp.ShortCompiler

open Disagreements LookupRows Compaction ParityCost BatchRows Wires ThreeStage

set_option exponentiation.threshold 300

def Encoders (C w₀ : ℕ) := ∀ w, w₀ ≤ w →
  ∃ code : Code (Binary (Fin w)) (Fin w), Separates code ∧ Encoder code (C*w)

def Collectors (C : ℕ) :=
  ∀ (m q w u : ℕ), 0 < m → q ≤ m → 0 < w → u ≤ 4*w →
    ∀ E : EightEdgeGraph m q,
      Moves (Peeling.deterministicCollector E u) w (C*(m*w))

def BlankScans := ∀ (ℓ s H h : ℕ) (hn : Length ℓ s = 2^H), s+s = 2^h →
  SortPins.Orders hn h ((s+s)*(8*h+4))

variable {h w C D w₀ : ℕ}

theorem iterations (h : ℕ) :
    3*((2^h/2^20 + 1).log2+1) ≤ 3*(h+2) := by
  have hp := Nat.two_pow_pos h
  have hh : 2^h/2^20+1 ≤ 2^(h+1) := by rw [pow_succ]; omega
  have ht := (Nat.le_log2 (Nat.two_pow_pos (h+1)).ne').mpr
    ((Nat.log2_self_le (Nat.succ_ne_zero _)).trans hh)
  rw [Nat.log2_two_pow] at ht
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ht)

theorem collect (hc : Collectors C) (hh : 256 ≤ h) (hw : 2*h ≤ w) :
    ∃ p : Collector (rowCount h) (slotsPerBank h),
      Collects (2^h/2^20) p ∧ Moves p w (C*(rowCount h*w)) := by
  unfold rowCount
  rw [← two_mul]
  have hp := Nat.two_pow_pos h
  have hu := lanes hh
  obtain ⟨E,he⟩ := records_graph_exists _ _ _ hu (Nat.mul_div_le (2^h) (2^20)) hp
  refine ⟨_,Peeling.deterministicCollector_log_collects E he,?_⟩
  have := iterations h
  exact hc _ _ _ _ (by omega) (by omega) (by omega) (by omega) E

def multiplier (C D : ℕ) := RowPins.coefficient (max C (2*D))

theorem physical (he : Encoders C w₀) (hc : Collectors D) (hw₀ : w₀ ≤ h)
    (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    ∃ Z : Physical h w, Works Z ∧ LocalCosts.Row Z (multiplier C D) := by
  obtain ⟨τ,hspread,hr⟩ := Rigid.exists_spreading_rigid w (by omega)
  obtain ⟨code,hs,hcode⟩ := he w (by omega)
  have hw' : 2*h ≤ w := by omega
  obtain ⟨p,hp,hmove⟩ := collect hc hh hw'
  refine ⟨configure hh hw' τ code p,⟨hspread,hr,hs,hp⟩,?_⟩
  apply RowPins.configured hh hw' τ hmove hcode
  · have hh' : D*(rowCount h*w) = 2*D*(2^h*w) := by unfold rowCount; ring
    rw [hh']
    exact Nat.mul_le_mul_right _ (le_max_right ..)
  · exact Nat.mul_le_mul_right _ (le_max_left ..)

theorem locals (he : Encoders C w₀) (hc : Collectors D) (hb : BlankScans) :
    LocalCosts.Locals (multiplier C D) w₀ := by
  have hC : 512 ≤ multiplier C D := by unfold multiplier RowPins.coefficient; omega
  refine ⟨by omega,?_⟩
  intro h w hm hh hw
  refine ⟨?_,physical he hc hm hh hw⟩
  exact SortPins.sorting hC hh hw (hb _ _ _ _ (size_eq hh) (block_eq hh))
    (Nat.mul_le_mul_left _ (by omega))

theorem compiler (he : Encoders C w₀) (hc : Collectors D) (hb : BlankScans) :
    CompileValue.Compiler (28*multiplier C D+2) w₀ :=
  LocalCosts.compiler (locals he hc hb)

end SuperlinearMcsp.ShortCompiler
