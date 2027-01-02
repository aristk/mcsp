/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Witness

/-!
# Circuit cost of checking canonical witness certificates
-/

noncomputable section

namespace SuperlinearMcsp.Witness

open Research.B2 Research.WireBuild Wires Filler
open scoped Classical

variable {N n q k : ℕ} {A : Set (Table n)}

def Live (A : Set (Table n)) (u : Bits n → Slot q) : Prop :=
  (fun b ↦ (u b).1) ∈ A ∧ ∀ i, (fun b ↦ (u b).2 i) ∈ A

private theorem rank_ready {u : Bits n → Slot q} (h : Live A u) :
    Ready A (Compare.bits q ∘ fun b ↦ rank q (u b).2) := by
  intro i
  have he (b) : (Compare.bits q (rank q (u b).2)) i = val ((u b).2 i) := by
    exact congrFun ((RecordPins.addressEquiv q).apply_symm_apply
      (ParityCost.bitEquiv q (u b).2)) i
  change (fun b ↦ bit (Compare.bits q (rank q (u b).2) i)) ∈ A
  simp only [he,Research.WireBuild.right]
  exact h.2 i

private theorem link_build {u v : Bits n → Slot q} (hu : Live A u) (hv : Live A v) :
    Build A (fun x ↦ decide (link (u x) (v x))) (4*q+2) := by
  have hc := Compare.available_bits q (fun b ↦ rank q (u b).2) (fun b ↦ rank q (v b).2) _
    (rank_ready hu) (rank_ready hv) (constant false)
  have h := gate (ready hv.1) (gate (ready hu.1) hc (· && ·)) (fun b a ↦ !b || a)
  convert h using 1
  · funext x
    apply Bool.eq_iff_iff.mpr
    simp [Compare.decideWith,link,imp_iff_not_or]
  · omega

private theorem valid_build (V : Circuit (N+q)) (x : Bits n → Bits N)
    (hx : ∀ i, (fun b ↦ x b i) ∈ A) {u : Bits n → Slot q} (hu : Live A u) :
    Build A (fun b ↦ decide (valid (accepted V (x b)) (u b))) (V.cost+2*q+3) := by
  have hc := copy_circuit (A := A) V (fun b ↦ Fin.append (x b) (u b).2)
    (by
      intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simpa only [Fin.append_left] using hx j
      · simpa only [Fin.append_right] using hu.2 j)
  have hz := all_gates (A := A) (a := 1) (fun i b ↦ !((u b).2 i))
    (fun i ↦ gate (ready (hu.2 i)) (constant false) (fun z _ ↦ !z))
  have h := gate (gate (ready hu.1) hc (· && ·))
    (gate (ready hu.1) hz (fun f z ↦ !f && z)) (· || ·)
  convert h using 1
  · funext b
    apply Bool.eq_iff_iff.mpr
    cases hf : (u b).1 <;> simp [hf,valid,accepted,funext_iff]
  · simp only [Fintype.card_fin]
    omega

/-- Each slot costs one copy of the verifier and a linear number of gates.
The circuit tests the flags and compares adjacent witnesses only. -/
theorem certificate_build (V : Circuit (N+q)) (x : Bits n → Bits N)
    (u : Bits n → Fin (k+1) → Slot q) (hx : ∀ i, (fun b ↦ x b i) ∈ A)
    (hu : ∀ i, Live A (fun b ↦ u b i)) :
    Build A (fun b ↦ decide (certificate (accepted V (x b)) (u b)))
      ((k+1)*(V.cost+6*q+9)) := by
  have hv := all_gates (fun i b ↦ decide (valid (accepted V (x b)) (u b i)))
    (fun i ↦ valid_build V x hx (hu i))
  have hl := all_gates (fun i : Fin k ↦ fun b ↦ decide (link (u b i.castSucc) (u b i.succ)))
    (fun i ↦ link_build (hu i.castSucc) (hu i.succ))
  have h := gate (ready (hu 0).1) (gate hv hl (· && ·)) (· && ·)
  refine Build_mono ?_ (show 0 + ((Fintype.card (Fin (k+1))*(V.cost+2*q+3+1) +
      Fintype.card (Fin k)*(4*q+2+1))+1)+1 ≤ (k+1)*(V.cost+6*q+9) from ?_)
  · convert h using 1
    funext b
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [certificate]
  · simp only [Fintype.card_fin]
    ring_nf
    omega

end SuperlinearMcsp.Witness
