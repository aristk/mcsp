/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ChoicePorts
import SuperlinearMcsp.NextChecks

/-!
# Comparing slot tags with addresses as the tie-breaker
-/

noncomputable section

namespace SuperlinearMcsp.SlotBits

open ParityCost LookupRows Stable
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {m r k d w : ℕ}

theorem key_lt (hm : m = 2^r) (z : Slot m) : key z < 2^(r+2) := by
  have hh := Nat.two_pow_pos r
  rw [pow_add]
  cases z <;> simp only [key] <;> omega

abbrev tagged (k d : ℕ) (hm : m = 2^r) := (ports hm).pair (integer k d)
abbrev Tag (m k : ℕ) := Slot m × Fin k

def earlier (x y : Tag m k) :=
  key x.1 < key y.1 ∨ (key x.1 = key y.1 ∧ x.2 < y.2)

theorem compare (hm : m = 2^r) (hk : k = 2^d) :
    Checks ((tagged k d hm).pair (tagged k d hm)) (fun v ↦ earlier v.1 v.2)
      (4*d+4*(r+2)) := by
  apply Checks.fixed
  intro n A x hc hx
  have hh := Compare.word_build (h := d) (fun b ↦ (x b).1.2.val)
    (fun b ↦ (x b).2.2.val) _ (fun b ↦ ⟨(x b).1.2.isLt.trans_eq hk,(x b).2.2.isLt.trans_eq hk⟩)
    (fun j hj ↦ hx.1.2 ⟨j,hj⟩) (fun j hj ↦ hx.2.2 ⟨j,hj⟩) (constant false)
  have he := Compare.word_build (h := r+2) (fun b ↦ key (x b).1.1)
    (fun b ↦ key (x b).2.1) _ (fun b ↦ ⟨key_lt hm _,key_lt hm _⟩)
    (fun i _ ↦ bits hc hx.1.1 i) (fun i _ ↦ bits hc hx.2.1 i) hh
  rw [zero_add] at he
  convert he using 1
  funext b
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  simp [earlier,Compare.decideWith]

theorem adjacent (hm : m = 2^r) (hk : k = 2^d) :
    Checks (ChoicePorts.certificate k d hm)
      (fun z ↦ Adjacent (key ∘ z.rows) z.p) (k*(4*d+4*(r+2)+1)) := by
  have hp : Prepares (ChoicePorts.certificate k d hm) ((tagged k d hm).family (Fin k))
      (fun z i ↦ (z.rows i,z.p i)) 0 :=
    Prepares.free (fun hx i ↦ ⟨(hx i).2.2,(hx i).2.1⟩)
  exact (Checks.neighbors (p := earlier) (compare hm hk) k).free hp

end SuperlinearMcsp.SlotBits
