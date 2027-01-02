/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BatchRouting
import SuperlinearMcsp.Rigid
import SuperlinearMcsp.Peeling

/-!
# Simultaneous batch descriptions supplied by one sparse support

No code, expanding family, or collector is an extra hypothesis of
the value theorem. Its choices need not be efficiently computable.
-/

noncomputable section

namespace SuperlinearMcsp.BatchRows

open Finset Subcalls Records Splice Disagreements LookupRows Neighbors

variable {h w : ℕ}

set_option exponentiation.threshold 300

theorem layout_exists (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    ∃ D : Physical h w, Works D := by
  obtain ⟨τ,he,hr⟩ := Rigid.exists_spreading_rigid w (by omega)
  obtain ⟨code,hc⟩ := CodeExistence.exists_separating_code w
  have hp : ∃ p : Collector (rowCount h) (slotsPerBank h),
      Collects (2^h / 2^20) p := by
    unfold rowCount
    rw [← two_mul]
    obtain ⟨E,hexp⟩ := Compaction.records_graph_exists
      (2^h) _ (2^h / 2^20) (lanes hh) (Nat.mul_div_le ..) (Nat.two_pow_pos h)
    exact ⟨_,Peeling.deterministicCollector_log_collects E hexp⟩
  obtain ⟨p,hcol⟩ := hp
  exact ⟨configure hh (by omega) τ code p,he,hr,hc,hcol⟩

theorem from_support (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    {S : Finset (Pair (X h w))} (lo : Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w))
    {L : Finset (Binary (W w))} (hl : L.card ≤ 2^(2*h)) :
    ∃ s : Fin (Transfer.levels h) → LocalData h w,
      AllWeights S (fun _ _ F ↦ Exact L (run F (routing hh) (Transfer.levels h) s)) := by
  obtain ⟨D,hd⟩ := layout_exists hh hw
  obtain ⟨s,_,hs⟩ := batch hd hh hw lo hi hl
  exact ⟨s,hs⟩

theorem from_circuit (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    {R : Research.B2.Circuit (2^h*w + 2^h*w)} (hR : Claims.Admits (2^h) w R)
    {L : Finset (Binary (W w))} (hl : L.card ≤ 2^(2*h)) :
    ∃ s : Fin (Transfer.levels h) → LocalData h w,
      Exact L (run (BinaryRelation.asWeight R) (routing hh) (Transfer.levels h) s) := by
  obtain ⟨s,hs⟩ := from_support hh hw (BinaryRelation.contains hR)
    (BinaryRelation.size_upper hR) hl
  exact ⟨s,hs _ _ (BinaryRelation.supported R) (BinaryRelation.normalized hR)⟩

end SuperlinearMcsp.BatchRows
