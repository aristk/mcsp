/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketValid
import SuperlinearMcsp.BundleWords
import SuperlinearMcsp.PrivateEnum

/-!
# Serializing an assignment to the final shared fields

Packet lengths depend only on widths. The receiver recovers all values
from a single bit string, in particular when some packets have length zero.
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

open SharedTape

def readFields {w : Width p E} (z : Fields w) (i : Row p E) := List.ofFn (z i)

variable (h : p = g+j) [Fintype E] {w : Width p E}

def transmit (z : Fields w) := cells (fields h (readFields z))

def serial (z : Fields w) : Bits := (transmit h z).flatten.flatten

theorem serial_length (z : Fields w) :
    (serial h z).length = ∑ i, w i := by
  rw [serial,transmit,payload_length]
  simp only [readFields,List.length_ofFn]

theorem same_sizes (x z : Fields w) :
    sizes (transmit h x) = sizes (transmit h z) := by
  simp only [sizes,transmit,map_cells,fields,List.map_ofFn,Function.comp_def,readFields,
    List.length_ofFn]

theorem receive_serial (x z : Fields w) :
    receive (sizes (transmit h x)) (serial h z) = transmit h z := by
  rw [same_sizes h x z, serial, ← List.append_nil (transmit h z).flatten.flatten, serialize]

theorem serial_injective (w : Width p E) : Function.Injective (serial h (w := w)) := by
  intro x z hx
  have he : transmit h x = transmit h z := by
    exact (receive_serial h x x).symm.trans ((congrArg (receive (sizes (transmit h x))) hx).trans
      (receive_serial h x z))
  funext a
  obtain ⟨⟨b,i⟩,rfl⟩ := (fuse h E).surjective a
  have hc : fields h (readFields x) b = fields h (readFields z) b := by
    rw [← get_cell (fields h (readFields x)) b [],← get_cell (fields h (readFields z)) b []]
    exact congrArg (fun y : List Accounting.Packet ↦ y.getD (number b) []) he
  apply List.ofFn_injective
  exact congrFun (List.ofFn_injective hc) i

variable [Fintype V] (S : Shape V E p d) (short : Row g V → Bits) (ext : Row p V → Bits)

theorem assign_serial (x z : Fields w) :
    assign (wiring S h short ext (readFields x)) (serial h z) =
      wiring S h short ext (readFields z) := by
  unfold assign wiring
  exact congrArg (fun y ↦ Wiring.mk y _ _) (receive_serial h x z)

theorem serial_sum {m : ℕ} (f : Bits → ZMod m) :
    Weighted.sumPrivate (∑ e, w e) f = ∑ z : Fields w, f (serial h z) :=
  Weighted.encode_sum (LocalProduct.toWord w rfl) _ (serial_length h)
    (serial_injective h w) f

end SuperlinearMcsp.GraphPackets
