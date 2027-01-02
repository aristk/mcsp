/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AccessScans
import SuperlinearMcsp.BlankScanCost
import SuperlinearMcsp.AccessScore

/-! # The complete gate count for testing one sorted RAM log. -/

noncomputable section

namespace SuperlinearMcsp.AccessSlices

open AccessPins ParityCost ThreeStage

variable {b ℓ H s t cap : ℕ}

theorem orders (b : ℕ) (hm : s+s = 2^H) : AccessScans.Orders s H b ((s+s)*(8*H+4)) :=
  ShortCompiler.marked_scans (key b) (nilKey b) hm

def charge (ℓ s t H b cap : ℕ) :=
  cost ℓ s t H b (AccessScans.totalCost ℓ s t b ((s+s)*(8*H+4))) cap

theorem replay (q : TwoScales.Test H cap) (hm : s+s = 2^H) (e : Slots ℓ s t)
    (hp : 0 < H) (hw : b ≤ 16*H) :
    Computes (logsIn ℓ s b) (fun u ↦ (ScheduledRam.value e u true : ZMod 2))
      (charge ℓ s t H b cap) := by
  have hs : 0 < s := by have := Nat.two_pow_pos H; omega
  exact replay_cost q hm e (AccessScans.checks _ _ _ _ _ _ e hs (orders b hm)) hp hw


theorem price (e : Slots ℓ s t) :
    charge ℓ s t H b cap =
      2^ℓ*s*(84*H+188*b+166) + 2^ℓ*(195*cap+224) + 4*(2^ℓ*2^ℓ) + 25 := by
  have he : 2^ℓ*t = s+s := by simpa [Router.Word] using Fintype.card_congr e
  unfold charge cost stageCost outBudget witnessCost logsCost mapFamilyCost mapCost rowsCost
    AccessScans.totalCost AccessScans.stageCost AccessScans.blankRowsCost
    AccessScans.localOrderCost AccessScans.runOrderCost AccessScans.finalOrderCost Length
  calc
    _ = 2^ℓ*s*(84*H+84*b+94) + 2^ℓ*(2^ℓ*t)*(52*b+36) +
        2^ℓ*(195*cap+224) + 4*(2^ℓ*2^ℓ) + 25 := by ring
    _ = _ := by rw [he]; ring

theorem bound (hm : s+s = 2^H) (e : Slots ℓ s t) (hp : 0 < H) (hw : b ≤ 16*H) :
    charge ℓ s t H b cap ≤ 2^ℓ * (2048*(2^H*H) + 195*cap) := by
  have hq : 2^ℓ ≤ s+s := by
    have hx : 2^ℓ*t = s+s := by simpa [Router.Word] using Fintype.card_congr e
    have ht : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega, Nat.mul_zero, hm] at hx
      exact (Nat.two_pow_pos H).ne hx
    exact (Nat.le_mul_of_pos_right _ ht).trans_eq hx
  have hs : 1 ≤ s := by have := Nat.two_pow_pos H; omega
  have hj : 1 ≤ 2^ℓ := Nat.two_pow_pos _
  have hg := Nat.mul_le_mul_left s (show 84*H+188*b+166 ≤ 3258*H by omega)
  have he := Nat.le_mul_of_pos_right s hp
  rw [price e, ← hm]
  calc
    _ ≤ 2^ℓ*s*(84*H+188*b+166) + 2^ℓ*(195*cap+224) + 4*(2^ℓ*2^ℓ) + 2^ℓ*25 :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hj) _
    _ = 2^ℓ * (s*(84*H+188*b+166)+(195*cap+224)+4*2^ℓ+25) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by
      rw [show s*(3258*H) = 3258*(s*H) by ring] at hg
      rw [Nat.add_mul]
      omega)

theorem replay_bound (q : TwoScales.Test H cap) (hm : s+s = 2^H) (e : Slots ℓ s t)
    (hp : 0 < H) (hw : b ≤ 16*H) :
    Computes (logsIn ℓ s b) (fun u ↦ (ScheduledRam.value e u true : ZMod 2))
      (2^ℓ * (2048*(2^H*H) + 195*cap)) :=
  (replay q hm e hp hw).mono (bound hm e hp hw)

end SuperlinearMcsp.AccessSlices
