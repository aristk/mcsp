/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnIteration
import SuperlinearMcsp.ColumnStart

/-!
# A uniform bound for all the local source lists at the later length
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Family InitialBundles PreparedInput WordRead
open LaterScale FinalLayer
open scoped Classical

variable {H₀ H : ℕ}

def initBound (f : FirstScale.Fixed H₀) (H : ℕ) :=
  reserve f + high H₀ H + loopCost (degree H₀) (startCost H₀ H) + D H₀ + 256

def sources (f : FirstScale.Fixed H₀) (H : ℕ) :=
  budgetAfter H₀ (initBound f H) (stages H₀ H)

theorem init_le (f : FirstScale.Fixed H₀) (H : ℕ) : initBound f H ≤ sources f H :=
  budgetAfter_le _ _ _

theorem layouts_le (f : FirstScale.Fixed H₀) (H : ℕ) : D H₀ ^ stages H₀ H ≤ sources f H := by
  refine le_trans (Nat.pow_le_pow_left (Nat.le_self_pow (by decide : 128 ≠ 0) _) _) ?_
  exact Nat.le_mul_of_pos_right _ (by unfold loopCost; omega)

def fixed (f : FirstScale.Fixed H₀) :=
  reserve f + 8 + LoopRules.length (degree H₀) 0 + 1 + (1 + degree H₀)*64 + D H₀ + 256

theorem init_poly (f : FirstScale.Fixed H₀) (hu : 10*used H₀ H ≤ H.log2) :
    initBound f H ≤ fixed f * (H.log2+1) := by
  have high' : high H₀ H ≤ 8*(H.log2+1) := by unfold high LaterScale.copies;omega
  have init' : startCost H₀ H ≤ 64*(H.log2+1) := by
    unfold startCost BundleRules.length low
    omega
  unfold initBound fixed loopCost
  have hd := Nat.mul_le_mul_left (degree H₀) init'
  nlinarith only [high',init',hd,Nat.zero_le H.log2,Nat.zero_le (H.log2 * reserve f),
    Nat.zero_le (H.log2 * LoopRules.length (degree H₀) 0),Nat.zero_le (H.log2 * D H₀)]

theorem sources_poly (f : FirstScale.Fixed H₀) (hu : 10*used H₀ H ≤ H.log2) :
    sources f H ≤ (D H₀)^8 * fixed f * (D H₀ ^ 128)^stages H₀ H * (H.log2+1) := by
  have hm : 1 ≤ initBound f H := by unfold initBound;omega
  refine le_trans (Nat.mul_le_mul_left ((D H₀ ^ 128)^stages H₀ H)
    ((loop_le f hm).trans (Nat.mul_le_mul_left _ (init_poly f hu)))) ?_
  exact le_of_eq (by ac_rfl)

set_option exponentiation.threshold 65536 in
/-- Even the product of 64 source-list overheads fits into U. No cost
depending on the choices can occur in the per-leaf inner loop. -/
theorem sources_limit (f : FirstScale.Fixed H₀) :
    ∃ N, ∀ H, N ≤ H → sources f H ^ 64 ≤ U H := by
  obtain ⟨N,hN⟩ := f.eventual 64 ((D H₀^8*fixed f)^64)
  obtain ⟨M,hM⟩ := ScaleTransfer.large_log N
  refine ⟨M,?_⟩
  intro H hh
  obtain ⟨_,hu,hp⟩ := hN H.log2 (hM H hh)
  have he : ((D H₀ ^ 128)^stages H₀ H)^64 ≤ (D H₀ ^ 65536)^stages H₀ H := by
    rw [← pow_mul,← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (D_pos H₀) (by omega)
  refine le_trans (Nat.pow_le_pow_left (sources_poly f (H := H) hu) 64) ?_
  rw [mul_pow,mul_pow]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)).trans
    (hp.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

end SuperlinearMcsp.Column
