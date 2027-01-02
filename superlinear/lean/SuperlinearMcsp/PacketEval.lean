/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketAssign

/-!
# Evaluation via shared and external packets

Under the local decoding equation, the two ordered traversals of a
graph with fields of variable width agree on every assignment.
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

open Weighted WeightedForest

variable {m : ℕ} (S : Shape V E p d) {f : Format} (h : p = g+f.j)
variable [Fintype V] [Fintype E]
variable (short : Row g V → Bits) (ext : Row p V → Bits)
variable (w : Width p E) (F : Factor p d V (ZMod m)) (K : Kernel m)

def Computes : Prop :=
  ∀ (z : Fields w) (x : Row g V) (i : Word f.j),
    let a := fuse h V (x,i)
    let y := S.inputs (readFields z) a.1 a.2
    term K (short x) i.val (ext a :: List.ofFn y) = F a.1 a.2 y

variable (hc : Computes S h short ext w F K)
include hc

theorem leaf (z : Fields w) (x : Row g V) :
    leafProduct K (wiring S h short ext (readFields z)) f (row S h short x) =
      ∏ i : Word f.j,
        let a := fuse h V (x,i)
        F a.1 a.2 (S.inputs (readFields z) a.1 a.2) := by
  rw [leafProduct,Control.Format.positions,range_fn,List.map_ofFn,List.prod_ofFn]
  apply Fintype.prod_congr
  intro i
  rw [Function.comp_apply,value,inputs]
  exact hc z x i

theorem product (z : Fields w) :
    ((cells (row S h short)).map
      (leafProduct K (wiring S h short ext (readFields z)) f)).prod =
      ∏ i, ∏ v, F i v (S.inputs (readFields z) i v) := by
  rw [map_cells,prod_cells]
  let q (a : Row p V) := F a.1 a.2 (S.inputs (readFields z) a.1 a.2)
  calc
    _ = ∏ x : Row g V, ∏ i : Word f.j, q (fuse h V (x,i)) :=
      Fintype.prod_congr _ _ (leaf S h short ext w F K hc z)
    _ = ∏ a : Row g V × Word f.j, q (fuse h V a) := (Fintype.prod_prod_type (fun a ↦ q (fuse h V a))).symm
    _ = ∏ a : Row p V, q a := Equiv.prod_comp _ _
    _ = _ := Fintype.prod_prod_type _

theorem direct (x : Fields w) :
    WeightedForest.direct K f (wiring S h short ext (readFields x)) = S.eval w F := by
  rw [WeightedForest.direct, shared_length]
  simp only [readFields,List.length_ofFn]
  rw [serial_sum (w := w) h, Shape.eval]
  apply Fintype.sum_congr
  intro z
  change ((cells (row S h short)).map (leafProduct K
    (SharedTape.assign (wiring S h short ext (readFields x)) (serial h z)) f)).prod = _
  rw [assign_serial]
  exact product S h short ext w F K hc z

end SuperlinearMcsp.GraphPackets
