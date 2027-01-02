/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketAssign

/-!
# Width seen at one position

A field is charged once at each incident port, including two ports of a
loop. The additional external packet contributes exactly its field length.
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

open Streams Forest

theorem port_width (xs : List Input) (i : ℕ) :
    positionWidth (xs.map Streams.shape) i = ((xs.map (view i)).map List.length).sum := by
  simp only [positionWidth,List.map_map,Function.comp_def,shape_width,view]
  rfl

variable (S : Shape V E p d) (h : p = g+j)
variable [Fintype V] [Fintype E]
variable (short : Row g V → Bits) (ext : Row p V → Bits) {w : Width p E} (z : Fields w)

theorem width_at (x : Row g V) (i : Word j) :
    widthAt (wiring S h short ext (readFields z)) (row S h short x) i.val =
      (ext (fuse h V (x,i))).length +
        ∑ k, w (S.edge (BundleIndex.join h (x.1,i)) x.2 k) := by
  rw [widthAt,port_width,inputs,List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_def,Shape.inputs,readFields,List.length_ofFn]

theorem width_bound {a b : ℕ} (hw : ∀ i, w i ≤ a) (he : ∀ i, (ext i).length ≤ b)
    (x : Row g V) (i : Word j) :
    widthAt (wiring S h short ext (readFields z)) (row S h short x) i.val ≤ b + d * a := by
  rw [width_at]
  refine Nat.add_le_add (he _) ?_
  exact (Finset.sum_le_sum (g := fun _ : Fin d ↦ a)
    (fun k _ ↦ hw (S.edge (BundleIndex.join h (x.1,i)) x.2 k))).trans_eq (by simp)

end SuperlinearMcsp.GraphPackets
