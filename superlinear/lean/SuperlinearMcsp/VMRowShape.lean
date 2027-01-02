/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMGuide
import SuperlinearMcsp.PacketFamily
import SuperlinearMcsp.VMProducts

/-!
# The fields of a control word as functions of the translated columns
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead Router Column RegularNetwork GraphPackets BundleIndex
open scoped Classical

variable {a k g j L M n p l d ℓ H : ℕ} {S T V E X : Type}
  {ro s : Data a} {z : T → Column.Tape S L} {ok : T → Prop} {f : Control.Format}

variable (G : Shape V E L d) (h : L = g+j)

theorem source_translation (v : V) (x : Word g) (i : Fin d) :
    source G h (x,v) i = Column.step x (source G h (0,v) i) := by
  simpa only [source,step_same] using edge_step (G.reduced h) x (0,v) i

def origin (v : V) (i : Fin d) := fuse h E (source G h (0,v) i,0)

theorem source_origin (v : V) (x : Word g) (i : Fin d) (y : Word j) :
    fuse h E (source G h (x,v) i,y) = Column.step (join h (x,y)) (origin G h v i) := by
  rw [source_translation]
  unfold origin
  refine Prod.ext ?_ rfl
  apply (join h).symm.injective
  simp only [Column.step,Shape.translate,pad_same,fuse,Equiv.coe_fn_mk,
    split_shift,Equiv.symm_apply_apply,ShiftLeg.xor_zero]

/-- At each low index the widths appear in the order of the stored streams.
The port mask is constant on the group. -/
abbrev Record (X : Type) (j d : ℕ) := (X × ℕ) × (Fin d → Word j × ℕ)

def record (labels : Row L V → X) (ext : Row L V → Bits) (w : Width L E) (v : V)
    (x : Word L) : Record X j d :=
  ((labels (x,v),(ext (x,v)).length),fun i ↦
    (GraphPackets.mask G h v i,w (Column.step x (origin G h v i))))

def span (d j n : ℕ) := (n+n) + d*(j+n)

def encodeRow (f : Control.Format) (c : ListCode X M) (u : Word j → Record X j d) :=
  let first : Control.Port := ⟨0,List.ofFn fun y ↦ (u y).1.2⟩
  let rest (i : Fin d) : Control.Port :=
    ⟨((u 0).2 i).1.val, List.ofFn fun y ↦ ((u y).2 i).2⟩
  RankedLeaves.cached f ⟨first :: List.ofFn rest,(c.vector (2^j)).put (fun i ↦ (u i).1.1)⟩

def cacheWord (f : Control.Format) (w : Accounting.Wiring) (q : ℕ) :=
  RankedLeaves.cached f (Evaluator.group (Rank.item w q).short (w.inputs (Rank.item w q)))

variable [Fintype V] [Fintype E]

theorem cache_eq (c : ListCode X M) (labels : Row L V → X) (ext : Row L V → Bits)
    (w : Width L E) (v : V) (x : Word g) :
    cacheWord f (wiring G h (cache h c labels) ext (readFields (emptyFields w))) (number (x,v)) =
      encodeRow f c (fun y ↦ record G h labels ext w v (join h (x,y))) := by
  let short := cache h c labels
  let net := wiring G h short ext (readFields (emptyFields w))
  have hi : Rank.item net (number (x,v)) = GraphPackets.row G h short (x,v) := get_cell _ _ _
  have he : Streams.shape (net.input (extEnd (x,v))) =
      ⟨0,List.ofFn fun y : Word j ↦ (ext (join h (x,y),v)).length⟩ := by
    rw [Streams.shape,Accounting.Wiring.input]
    dsimp only [net]
    rw [external_packet,fields,List.map_ofFn]
    rfl
  have hw (i : Fin d) : Streams.shape (net.input (wireEnd G h (x,v) i)) =
      ⟨(GraphPackets.mask G h v i).val,
        List.ofFn fun y : Word j ↦ w (Column.step (join h (x,y)) (origin G h v i))⟩ := by
    simp only [Streams.shape,Accounting.Wiring.input,net,wire_packet,fields,List.map_ofFn,
      Function.comp_def,readFields,List.length_ofFn,source_origin]
    rfl
  change cacheWord f net _ = _
  rw [cacheWord,hi,Evaluator.group,Accounting.Wiring.inputs,GraphPackets.row,List.map_cons,List.map_cons,
    he,List.map_ofFn,List.map_ofFn]
  simp only [Function.comp_def,hw]
  rfl

end SuperlinearMcsp.WordBlock.VM.Columns
