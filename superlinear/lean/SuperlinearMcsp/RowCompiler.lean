/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BlockAssembly
import SuperlinearMcsp.RowBudget
import SuperlinearMcsp.LocalCosts

/-!
# Compiling the recursive row from an encoder and a collector

No correctness property is required of the lists in the row. Each
child sees all eight calls on every assignment of the private bits,
including assignments for which the parent factor vanishes.
-/

noncomputable section

namespace SuperlinearMcsp.RowPins

open ParityCost LookupRows BatchRows Records Disagreements
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {h w C a g : ℕ}

abbrev decisions (h w : ℕ) :=
  ChoicePorts.row h w (slotsPerBank h) (h-5) (length h)

abbrev incoming (h w : ℕ) := (BatchCost.input h w).pair (decisions h w)

abbrev operand (h w : ℕ) := Data h w (rowCount h) (slotsPerBank h)

theorem rear (h w : ℕ) :
    Prepares (incoming h w) (BatchCost.small h w)
      (fun z ↦ back z.2.2.2.2)
      ((slotsPerBank h+slotsPerBank h)*(25*w)) := by
  have hp : Prepares (incoming h w)
      (ChoicePorts.trace (slotsPerBank h+slotsPerBank h) (h-5) w (length h))
      (fun z ↦ z.2.2.2.2) 0 :=
    Prepares.free (fun hx ↦ hx.2.2.2.2)
  exact ((TracePins.rear _ _ _ (length h)).prior hp).after (TracePins.shortened h w)

theorem front (s : LocalData h w) {hw : h ≤ w} (ha : s.addr = labels h w hw)
    (hi : s.idx = banks (2^h)) {ht : 2*rowCount h+1 ≤ 2^w}
    (htag : s.tag = SlotBits.tag (rowCount h) w ht) (hp : Moves s.collect w a) :
    Prepares (incoming h w) (BatchCost.small h w) (fun u ↦ s.go u.1 u.2)
      (ForwardPins.budget (rowCount h) (slotsPerBank h) w a) := by
  have h₁ := ForwardPins.build hp (length h) ht (P := incoming h w) (d := h-5)
    (s := fun x ↦ s.marks x.2) (t := fun x ↦ x.2.2.2.1)
    (u := fun x ↦ s.indices x.1 x.2) (v := fun x ↦ s.table x.1 x.2)
    (z := fun x ↦ x.2.2.2.2)
    (fun hx ↦ ⟨marks s hx,hx.2.2.2.1⟩)
    (fun hc hx ↦ ⟨indices s hi hc hx,stored s ha hc hx⟩) (fun hx ↦ hx.2.2.2.2)
  unfold Setup.go
  rw [htag]
  exact h₁.after (TracePins.shortened h w)

theorem block (hh : 256 ≤ h) (hw : 2*h ≤ w) (s : LocalData h w)
    (R : Relation h w) (ha : s.addr = labels h w (by omega))
    (hi : s.idx = banks (2^h))
    (htag : s.tag = SlotBits.tag (rowCount h) w (short_bound hh hw))
    (hp : Moves s.collect w a) (he : Encoder s.code g)
    (hb : a ≤ C*(2^h*w)) (hg : g ≤ C*w) :
    BlockCost (BatchCost.input h w) (BatchCost.small h w) (s.plan (BinaryRelation.asWeight R))
      (coefficient C * (R.cost + 2^h*w)) := by
  have hL := lanes hh
  have hk : slotsPerBank h + slotsPerBank h ≤ 2^h := by omega
  have hm := length h
  have ht := BatchCost.short_length hh
  have hq : 2^h/2^20 ≤ rowCount h := by unfold rowCount; omega
  have h₀ := ChoicePorts.compact_row h w hm ht
  have h₁ := score s R hm ht hq hp he ha (by omega)
  exact BlockCost.assemble (test := test s R) h₀ h₁ (factor s R)
    (front s ha hi htag hp) (rear h w)
    (row_bound rfl hk (by omega) (by omega) hb hg R.cost)

theorem configured (hh : 256 ≤ h) (hw : 2*h ≤ w)
    (τ : Fin 48 → Equiv.Perm (W w)) {code : Code (Binary (W w)) (W w)}
    {p : Collector (rowCount h) (slotsPerBank h)}
    (hp : Moves p w a) (he : Encoder code g)
    (hb : a ≤ C*(2^h*w)) (hg : g ≤ C*w) :
    LocalCosts.Row (configure hh hw τ code p) (coefficient C) := by
  intro R s hs
  obtain ⟨seed,fixed,rfl⟩ := hs
  exact block hh hw _ R rfl rfl rfl hp he hb hg

end SuperlinearMcsp.RowPins
