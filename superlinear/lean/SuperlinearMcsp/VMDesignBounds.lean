/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDesign
import SuperlinearMcsp.VMRankScale

/-!
# Field widths and endpoint numbers at a valid frame
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead Router Column RegularNetwork GraphPackets BundleIndex
open scoped Classical

variable {a k g j L M n p l d ℓ H : ℕ} {S T V E X : Type}
  {ro s : Data a} {z : T → Column.Tape S L} {ok : T → Prop} {f : Control.Format}

open Accounting

variable [Fintype V] [Fintype E] [Fintype S] {h : L = g+f.j}
  {R : Design V E S L d f.j n ℓ H} {u : Column.Tape S L} {D : Bits} {w : Wiring} {q : ℕ}

theorem port_bit_limit {r : Control.Port} (hr : r.Valid f) : r.widths.sum < 2^(f.j+f.b) := by
  have hh := List.sum_le_length_nsmul r.widths (2^f.b - 1)
    (fun t ht ↦ Nat.le_sub_one_of_lt (hr.widthsFit t ht))
  rw [hr.size,Control.Format.positions,smul_eq_mul] at hh
  rw [pow_add]
  exact hh.trans_lt (Nat.mul_lt_mul_of_pos_left
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _))

theorem endpoint_limit (hw : Forest.Ready w f H) {r : Accounting.Group} (hr : r ∈ w.groups)
    {e : Endpoint} (he : e ∈ r.endpoints) :
    (packetStream f.positions (w.packet e.source)).length < 2^(f.j+f.b) := by
  have hp := (hw.fields r hr).ports (Streams.shape (w.input e))
    (List.mem_map_of_mem (List.mem_map_of_mem he))
  rw [packetStream_eq_flatten (hw.shape.endpointPacketsSized r hr e he),List.length_flatten]
  exact port_bit_limit hp

namespace Design.Exact

variable (b : R.Exact h f u D w)
include b

theorem groups : w.groups.length = Fintype.card V * 2^g := by
  obtain ⟨_,_,_,rfl⟩ := b.layout
  rw [wiring,cells_length,Fintype.card_prod,Fintype.card_fin,mul_comm]

theorem shared : w.shared.length = Fintype.card E * 2^g := by
  obtain ⟨_,_,_,rfl⟩ := b.layout
  rw [wiring,cells_length,Fintype.card_prod,Fintype.card_fin,mul_comm]

theorem external : w.external.length = Fintype.card V * 2^g := by
  obtain ⟨_,_,_,rfl⟩ := b.layout
  rw [wiring,cells_length,Fintype.card_prod,Fintype.card_fin,mul_comm]

theorem ends (hq : q < Fintype.card V * 2^g) :
    (Rank.item w q).endpoints.length = d+1 := by
  obtain ⟨_,_,_,rfl⟩ := b.layout
  obtain ⟨v,x,rfl⟩ := numbered_row hq
  rw [group_at,GraphPackets.ends]

theorem first (hq : q < Fintype.card V * 2^g)
    (hi : 0 < (Rank.item w q).endpoints.length) :
    ((Rank.item w q).endpoints[0]'hi).source = .external q := by
  obtain ⟨_,_,_,rfl⟩ := b.layout
  exact ext_at _ _ _ _ _ hq hi

theorem next (hq : q < Fintype.card V * 2^g) (i : Fin d)
    (hi : i.val + 1 < (Rank.item w q).endpoints.length) :
    ((Rank.item w q).endpoints[i.val+1]'hi).source = .shared (portIndex R.graph h q i) := by
  obtain ⟨_,_,_,rfl⟩ := b.layout
  exact shared_at _ _ _ _ _ hq i hi

theorem outside_lt (hw : Forest.Ready w f H) (hq : q < Fintype.card V * 2^g) :
    (outside w f.j q).length < 2^(f.j+f.b) := by
  have hi : 0 < (Rank.item w q).endpoints.length := by rw [b.ends hq];omega
  have he := endpoint_limit hw (Rank.member (hq.trans_eq b.groups.symm)) (List.getElem_mem hi)
  rw [b.first hq] at he
  exact he

theorem cache_lt (hw : Forest.Ready w f H) (hf : Rank.Fits f H k a)
    (hq : q < Fintype.card V * 2^g) : cacheWord f w q < 2^a :=
  (RankedLeaves.cached_lt (hw.fields _ (Rank.member (hq.trans_eq b.groups.symm)))).trans_le
    (hf.cache.trans hf.address)

end Design.Exact

end SuperlinearMcsp.WordBlock.VM.Columns
