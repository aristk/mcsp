/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RestoreProgram
import SuperlinearMcsp.TermTape
import SuperlinearMcsp.PatchLabels
import SuperlinearMcsp.GroupingCharge

/-!
# The end of the round adds a fixed multiple of the width of an index
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d k m v b s l a T H J K : ℕ}

open Trigger

def endCharge (H K : ℕ) := 1 + D H + K + LoopRules.length (baseDegree H) 1

theorem end_charge (H K b s : ℕ) :
    LocalChart.bits 1 (D H) b s (K * (b+1)) + LoopRules.length (baseDegree H) b ≤
      s + endCharge H K * (b+1) := by
  refine (Nat.add_le_add_left (loop_charge _ _) _).trans ?_
  unfold endCharge LocalChart.bits
  rw [show s + (1 + D H + K + LoopRules.length (baseDegree H) 1) * (b + 1) =
    (1 * (s+b) + (1 * D H * b + K * (b+1)) + LoopRules.length (baseDegree H) 1 * (b+1))
      + (1 + D H) by ring]
  exact Nat.le_add_right _ _

variable [Fintype V] [Fintype E]

theorem end_labeled (hR : CodedRestore m H J K) (A : Family (Inputs m) V E (g + span H) (D H))
    (hg : 0 < g) {e : ℝ} (hl : A.Bound l) (hb : A.EnergyBound e) (hr : A.Labels s a T)
    (hw : D H ^ 32 * l + J < 2 ^ b) (ha : a < 2 ^ b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family (Inputs m) (Group (span H) V) F g (baseDegree H)),
      B.value = A.value ∧ B.count = A.count ∧ B.Open ∧
      B.Bound (D H ^ 32 * l + J) ∧ B.EnergyBound (multiplier H * e +
        J * (A.positions:ℝ)^Price.beta) ∧ B.Labels (s + endCharge H K * (b+1)) a T ∧
      Extends B.Term B.positions A.Term A.positions := by
  have hi : l < 2 ^ b := lt_of_le_of_lt ((Nat.le_mul_of_pos_left _
    (pow_pos (D_pos H) 32)).trans (Nat.le_add_right _ _)) hw
  have hw₀ (i j) := lt_of_le_of_lt (hl i j) hi
  obtain ⟨F,fi,U,hU⟩ := hR V E g
  obtain ⟨L,c,r,ht⟩ := hU b
  choose u o z hu he hc using fun i ↦ ht (A.shape i) (A.width i) (hw₀ i)
  let B : Family (Inputs m) (Group (span H) V) F g (baseDegree H) :=
    { Layout := A.Layout, Term := A.Term, graph := U ∘ A.graph,
      which := A.which, width := u,
      factors := fun i ↦ applyPatch (A.shape i) (A.width i) (o i) r (z i) (A.factors i) }
  have hv : B.value = A.value := by
    refine Fintype.sum_congr _ _ fun i ↦ ?_
    funext x
    change (U (A.shape i)).eval (u i)
      (applyPatch (A.shape i) (A.width i) (o i) r (z i) (A.factors i)) x = _
    rw [evaluate,Shape.eval_apply,Shape.cut_eval]
    simp only [hc]
  have hwB : B.Bound (D H ^ 32 * l + J) := fun i ↦ hu i l (hl i)
  have hrB := hr.patch ha hw₀ B (fun i ↦ i) o c r z (fun _ ↦ rfl)
  obtain ⟨w,hs⟩ := mask_exists hg
  refine ⟨_,_,B.absorb w,(B.absorb_value w).trans hv,rfl,B.absorb_open hs,
    B.absorb_bound w hwB,B.absorb_energy w ?_,?_,?_⟩
  · intro i
    exact (he i).trans (add_le_add (mul_le_mul_of_nonneg_left (hb i) (multiplier_nonneg H)) le_rfl)
  · exact (hrB.absorb w (b := b) (fun i j ↦ lt_of_le_of_lt (hwB i j) hw)).mono
      (end_charge H K b s) (one_mul a).le le_rfl
  · apply Extends.same
    change Fintype.card (Group g (Group (span H) V)) ≤ _
    rw [end_size]
    exact le_rfl

end SuperlinearMcsp.RegularNetwork.Family
