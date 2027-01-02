/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketIncidence

/-!
# Validity and payload length of the graph packets
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

variable (S : Shape V E p d) {f : Format} (h : p = g+f.j)
variable [Fintype V] [Fintype E]
variable (short : Row g V → Bits) (ext : Row p V → Bits) (z : Row p E → Bits)

theorem port_ok (x : Row g V) (a : Endpoint) (ha : a ∈ (row S h short x).endpoints) :
    a.mask < f.positions ∧ ((wiring S h short ext z).packet a.source).length = f.positions := by
  change a ∈ extEnd x :: List.ofFn (wireEnd S h x) at ha
  rcases List.mem_cons.mp ha with he | he
  · subst a
    rw [external_packet]
    exact ⟨Nat.two_pow_pos _,List.length_ofFn⟩
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    rw [wire_packet]
    exact ⟨(mask S h x.2 k).isLt,List.length_ofFn⟩

theorem packets_sized [Fintype X] (q : Row p X → Bits)
    (a : Accounting.Packet) (ha : a ∈ cells (fields h q)) : a.length = f.positions := by
  obtain ⟨x,rfl⟩ := mem_cells.mp ha
  exact List.length_ofFn

theorem valid : (wiring S h short ext z).Valid f := by
  refine ⟨?_,packets_sized h z,packets_sized h ext,?_,?_,incidence S h short ext z⟩
  · simp only [wiring,cells_length]
  · intro y hy
    obtain ⟨x,rfl⟩ := mem_cells.mp hy
    exact fun a ha ↦ (port_ok S h short ext z x a ha).1
  · intro y hy
    obtain ⟨x,rfl⟩ := mem_cells.mp hy
    exact fun a ha ↦ (port_ok S h short ext z x a ha).2

theorem payload_length [Fintype X] (u : p = g+j) (q : Row p X → Bits) :
    (cells (fields u q)).flatten.flatten.length = ∑ x, (q x).length := by
  rw [← SharedTape.total_length,SharedTape.lengths,SharedTape.sizes,map_cells,map_cells,
    sum_cells,← Equiv.sum_comp (fuse u X) (fun x ↦ (q x).length)]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [fields,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem shared_length :
    (wiring S h short ext z).sharedBits f = ∑ x, (z x).length := by
  rw [Wiring.sharedBits,sharedStreams_eq_flatten _ _ (valid S h short ext z)]
  exact payload_length h z

theorem external_length :
    (wiring S h short ext z).externalBits f = ∑ x, (ext x).length := by
  rw [Wiring.externalBits,externalStreams_eq_flatten _ _ (valid S h short ext z)]
  exact payload_length h ext

end SuperlinearMcsp.GraphPackets
