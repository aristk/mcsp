/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.TermTape
import SuperlinearMcsp.StepProgram
import SuperlinearMcsp.PatchLabels

/-!
# Grouping with simultaneous energy, size, and local table guarantees
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d D k m v b s l a T : ℕ}

variable [Fintype V] [Fintype E]
variable (A : Family (Inputs m) V E p d) (u : q = g + t) (hd : 2^t = d)
variable (P : PairProtocol (ZMod m) v) (he : 2 ∣ d)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
include u hd P he in
theorem labeled_group (hp : A.Open) (h : p = q + samples n)
    (hs : 2^n = 2*d) (hd₀ : 4 ≤ d) (hv : 24 ≤ v) (hv' : v ≤ 131072)
    {e : ℝ} (hl : A.Bound l) (hb : A.EnergyBound e) (hr : A.Labels s a T)
    (hw : l < 2 ^ b) (ha : a < 2 ^ b) :
    ∃ B : Family (Inputs m) V (StepBase V E d) g (nextDegree d),
      B.value = A.value ∧ B.count ≤ A.count * groupFactor d ∧
      B.Bound (groupFactor d * l) ∧
      B.EnergyBound (Price.rho * e + addition d * (A.positions:ℝ)^Price.beta) ∧
      B.Labels (LocalChart.bits (groupFactor d) d b s (programBits d b)) (groupFactor d*a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  have hc : ∀ i, Nonempty ((A.graph i).Paint h) :=
    fun i ↦ (A.graph i).exists_paint h hs (hp i)
  let C := fun i ↦ Classical.choice (hc i)
  have hw' : ∀ i j, A.width i j < 2 ^ b := fun i j ↦ lt_of_le_of_lt (hl i j) hw
  choose r hf using fun i ↦
    (C (A.which i)).program_eval u hd (A.width i) P hd₀ he (hw' i) (A.factors i)
  let loc (i : A.Term) (z : Decisions g d V) :=
    (C (A.which i)).batch u hd (A.width i) v z
  let Z (i : A.Term) (z : Decisions g d V) := applyPatch (A.shape i) (A.width i)
    (loc i z) (codeAt P hd₀ he) (r i z) (A.factors i)
  let B := A.grouped C u hd v he Z
  refine ⟨B,?_,A.grouped_count C u hd v he Z hs hd₀,A.grouped_width C u hd v he Z hd₀ hv hl,
    A.grouped_energy C u hd v he Z hd₀ hv hv' hb,?_,A.grouped_tape C u hd v he Z hd₀ hs⟩
  · unfold value
    change (∑ z : A.Term × Decisions g d V, _) = _
    rw [Fintype.sum_prod_type]
    exact Fintype.sum_congr _ _ fun i ↦ (hf i).symm
  · exact hr.patch ha hw' B (fun i ↦ i.1) (fun i ↦ loc i.1 i.2) (programCode d b he)
      (codeAt P hd₀ he) (fun i ↦ r i.1 i.2) (fun _ ↦ rfl)

end SuperlinearMcsp.RegularNetwork.Family
