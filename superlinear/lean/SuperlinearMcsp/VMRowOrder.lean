/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRowRequest

/-!
# Direct row and port addressing for the frame writer
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead Router Column RegularNetwork GraphPackets BundleIndex
open scoped Classical

variable {a k g j L M n p l d ℓ H : ℕ} {S T V E X : Type}
  {ro s : Data a} {z : T → Column.Tape S L} {ok : T → Prop} {f : Control.Format}

open Accounting

variable [Fintype V] [Fintype E] {q : ℕ}

def ordinal (V : Type) [Fintype V] := (Fintype.equivFin V).symm

theorem number_at (b : Fin (Fintype.card V)) (x : Word g) :
    number (x,ordinal V b) = x.val + 2^g * b.val := by
  rw [number_pair,ordinal,Equiv.apply_symm_apply]

theorem number_bound (x : Word g) (b : Fin (Fintype.card V)) :
    x.val + 2^g * b.val < Fintype.card V * 2^g := by
  simpa only [number_at,Fintype.card_prod,Fintype.card_fin,Nat.mul_comm (2^g) (Fintype.card V)]
    using number_lt (x,ordinal V b)

theorem numbered_row (hq : q < Fintype.card V * 2^g) :
    ∃ v : V, ∃ x : Word g, q = number (x,v) := by
  have hc : q < Fintype.card (Fin (2^g) × V) := by
    rwa [Fintype.card_prod,Fintype.card_fin,mul_comm]
  let r := (order (2^g) V).symm ⟨q,hc⟩
  exact ⟨r.2,r.1,by simp [number,r]⟩

theorem cell_at [Fintype X] {Y : Type} (f : Row g X → Y) (x : Row g X)
    (hx : number x < (cells f).length) : (cells f)[number x] = f x := by
  have hh := get_cell f x (f x)
  rwa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,Option.getD_some] at hh

variable (G : Shape V E L d) (h : L = g+j)
    (short : Row g V → Bits) (ext : Row L V → Bits) (bits : Row L E → Bits)

def portIndex (q : ℕ) (i : Fin d) : ℕ :=
  if hq : q < Fintype.card (Row g V) then
    number (source G h ((order (2^g) V).symm ⟨q,hq⟩) i)
  else 0

theorem port_number (r : Row g V) (i : Fin d) :
    portIndex G h (number r) i = number (source G h r i) := by
  rw [portIndex,dite_eq_left (number_lt r)]
  change number (source G h ((order (2^g) V).symm (order (2^g) V r)) i) = _
  rw [Equiv.symm_apply_apply]

theorem port_bound (hq : q < Fintype.card V * 2^g) (i : Fin d) :
    portIndex G h q i < Fintype.card E * 2^g := by
  obtain ⟨v,x,rfl⟩ := numbered_row hq
  rw [port_number]
  simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm] using number_lt (source G h (x,v) i)

theorem group_at (r : Row g V) :
    Rank.item (wiring G h short ext bits) (number r) = GraphPackets.row G h short r :=
  get_cell _ _ _

theorem ext_at (hq : q < Fintype.card V * 2^g)
    (hi : 0 < (Rank.item (wiring G h short ext bits) q).endpoints.length) :
    ((Rank.item (wiring G h short ext bits) q).endpoints[0]'hi).source = .external q := by
  obtain ⟨v,x,rfl⟩ := numbered_row hq
  simp only [group_at,GraphPackets.row,List.getElem_cons_zero,extEnd]

theorem shared_at (hq : q < Fintype.card V * 2^g) (i : Fin d)
    (hi : i.val + 1 < (Rank.item (wiring G h short ext bits) q).endpoints.length) :
    ((Rank.item (wiring G h short ext bits) q).endpoints[i.val+1]'hi).source =
      .shared (portIndex G h q i) := by
  obtain ⟨v,x,rfl⟩ := numbered_row hq
  simp only [group_at,GraphPackets.row,List.getElem_cons_succ,List.getElem_ofFn,wireEnd,
    Fin.eta,port_number]

def outside (w : Wiring) (j q : ℕ) := packetStream (2^j) (w.packet (.external q))

theorem outside_at (r : Row g V) :
    outside (wiring G h short ext bits) j (number r) = (fields h ext r).flatten := by
  change packetStream _ ((wiring G h short ext bits).packet (extEnd r).source) = _
  rw [external_packet]
  exact packetStream_eq_flatten List.length_ofFn

theorem len_at (w : Width L E) (x : Word g) (e : E)
    (hi : number (x,e) < (wiring G h short ext (readFields (emptyFields w))).shared.length) :
    packetStreamLength (2^j)
      ((wiring G h short ext (readFields (emptyFields w))).shared[number (x,e)]'hi) =
      ∑ y : Word j, w (join h (x,y),e) := by
  simp only [wiring,cell_at,packetStreamLength,packetStream_eq_flatten
    (show (fields h (readFields (emptyFields w)) (x,e)).length = 2^j from List.length_ofFn)]
  simp only [List.length_flatten,fields,List.map_ofFn,List.sum_ofFn,Function.comp_def,readFields,
    List.length_ofFn]
  rfl

end SuperlinearMcsp.WordBlock.VM.Columns
