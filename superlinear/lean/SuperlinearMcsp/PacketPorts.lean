/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketIndex

/-!
# Shared and external packets of one repeated graph

The extra port listed first at each group supplies external fields.
All subsequent ports are numbered by the original graph directions.
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

variable (S : Shape V E p d) (h : p = g+j)
variable [Fintype V] [Fintype E]
variable (short : Row g V → Bits) (ext : Row p V → Bits) (z : Row p E → Bits)

def extEnd (x : Row g V) : Endpoint := ⟨.external (number x),0⟩

def wireEnd (x : Row g V) (k : Fin d) : Endpoint :=
  ⟨.shared (number (source S h x k)),(mask S h x.2 k).val⟩

def row (x : Row g V) : Accounting.Group :=
  ⟨extEnd x :: List.ofFn (wireEnd S h x), short x⟩

def wiring : Wiring :=
  ⟨cells (fields h z),cells (fields h ext),cells (row S h short)⟩

theorem external_packet (x : Row g V) :
    (wiring S h short ext z).packet (extEnd x).source = fields h ext x := by
  exact get_cell (fields h ext) x []

theorem wire_packet (x : Row g V) (k : Fin d) :
    (wiring S h short ext z).packet (wireEnd S h x k).source = fields h z (source S h x k) := by
  exact get_cell (fields h z) (source S h x k) []

theorem external_at (x : Row g V) (i : Word j) :
    Streams.view i.val ((wiring S h short ext z).input (extEnd x)) =
      ext (fuse h V (x,i)) := by
  rw [Wiring.input,external_packet]
  have hh := view_fields h ext x i 0
  rw [ShiftLeg.xor_zero] at hh
  exact hh

theorem wire_at (x : Row g V) (i : Word j) (k : Fin d) :
    Streams.view i.val ((wiring S h short ext z).input (wireEnd S h x k)) =
      z (S.edge (BundleIndex.join h (x.1,i)) x.2 k) := by
  rw [Wiring.input,wire_packet,← edge_split S h x k i]
  exact view_fields h z _ _ (mask S h x.2 k)

theorem inputs (x : Row g V) (i : Word j) :
    ((wiring S h short ext z).inputs (row S h short x)).map (Streams.view i.val) =
      ext (fuse h V (x,i)) :: List.ofFn (S.inputs z (BundleIndex.join h (x.1,i)) x.2) := by
  rw [Wiring.inputs,row,List.map_cons,List.map_cons,external_at,List.map_ofFn,List.map_ofFn]
  refine congrArg (_ :: ·) (congrArg List.ofFn ?_)
  funext k
  exact wire_at S h short ext z x i k

theorem ends (x : Row g V) :
    (row S h short x).endpoints.length = d+1 := by simp [row]

end SuperlinearMcsp.GraphPackets
