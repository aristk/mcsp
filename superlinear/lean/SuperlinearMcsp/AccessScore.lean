/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AccessStages
import SuperlinearMcsp.PrivateFactors

/-!
# Charging all private sorting bits and all calls to the routing circuit

The local checks are parameterized by their gate count, independent of
the capacity of the routing circuit. The certificate is guessed once.
-/

noncomputable section

namespace SuperlinearMcsp.AccessSlices

open AccessKeys Router AccessPins Padding ParityCost ThreeStage Initialization Memory
open scoped Classical

variable {b ℓ H s t cap g : ℕ}

def localCheck (e : Slots ℓ s t) (v : Output ℓ s t b) :=
  stageScans e v.1 v.2 ∧ adjacent zeros zeros (rows v.1)

def cost (ℓ s t H b g cap : ℕ) :=
  3*outBudget ℓ s t H b + (3*stageCost ℓ cap + g + 3) + 1

variable (q : TwoScales.Test H cap) (hm : s+s = 2^H) (e : Slots ℓ s t)

theorem score (hc : ParityCost.Checks (logsOut ℓ s t H b) (localCheck e) g) :
    Computes (framePins ℓ s t H b) (fun z ↦ contribution 16 (TestField.trace q.circuit) hm
      e z.1 z.2.1 z.2.2 true) (3*stageCost ℓ cap + g + 3) := by
  have he : Prepares (framePins ℓ s t H b) (logsOut ℓ s t H b) Prod.snd 0 :=
    Prepares.free (fun hx ↦ hx.2)
  apply (((transfers (b := b) q hm e).mul (hc.free he).computes).mono (by omega :
    stageCost ℓ cap + stageCost ℓ cap+1+stageCost ℓ cap+1+g+1 ≤ 3*stageCost ℓ cap+g+3)).congr
  intro u
  simp only [contribution,Bool.toNat_true,Nat.cast_one,Function.comp_apply,localCheck]
  congr 2

set_option synthInstance.maxSize 1024

theorem private_count (hc : ParityCost.Checks (logsOut ℓ s t H b) (localCheck e) g) :
    Computes (logsIn ℓ s b) (fun u ↦ count 16 (TestField.trace q.circuit) hm e u true)
      (cost ℓ s t H b g cap) := by
  let f (u : Input ℓ s (Key b)) (v : Output ℓ s t b) :=
    contribution 16 (TestField.trace q.circuit) hm e u v.1 v.2 true
  have hx := Computes.sum_compact (P := logsIn ℓ s b) (f := f)
    (out_compact (ℓ := ℓ) (t := t) (b := b) hm) (score q hm e hc)
  apply hx.congr
  intro u
  exact Fintype.sum_prod_type (f u)

include q hm in
theorem replay_cost (hc : ParityCost.Checks (logsOut ℓ s t H b) (localCheck e) g)
    (hp : 0 < H) (hw : b ≤ 16*H) :
    Computes (logsIn ℓ s b) (fun u ↦ (ScheduledRam.value e u true : ZMod 2))
      (cost ℓ s t H b g cap) :=
  (private_count q hm e hc).congr fun _ ↦ count_eq q.exact hp hw _ _ _ _

end SuperlinearMcsp.AccessSlices
