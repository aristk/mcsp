/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketPorts

/-!
# Exact multiplicities of packet references

The port permutation gives a weighted sum identity. Testing it on each
source separately recovers list permutation, even for empty fields and
two different ports referring to the very same packet.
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

theorem wire_end_sum (f : StreamRef → ℕ) :
    (∑ x : Row g V, ∑ k, f (wireEnd S h x k).source) =
      (∑ x : Row g E, f (.shared (number x))) + ∑ x : Row g E, f (.shared (number x)) := by
  let G (x : Row g E × Fin 2) := f (.shared (number x.1))
  have ha : (∑ x : Row g V, ∑ k, f (wireEnd S h x k).source) =
      ∑ a : Row g V × Fin d, G ((S.reduced h).endPort.symm a) := by
    conv_rhs => rw [Fintype.sum_prod_type]
    rfl
  rw [ha,Equiv.sum_comp,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,G,Finset.sum_add_distrib]

theorem incidence_sum (f : StreamRef → ℕ) :
    ((wiring S h short ext z).incidence.map f).sum =
      ((∑ x : Row g E, f (.shared (number x))) + ∑ x : Row g E, f (.shared (number x))) +
        ∑ x : Row g V, f (.external (number x)) := by
  rw [Wiring.incidence,List.map_map,sum_flat,wiring]
  rw [map_cells,sum_cells,← wire_end_sum S h f,Nat.add_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [row,List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn]
  rfl

theorem required_sum (f : StreamRef → ℕ) :
    ((wiring S h short ext z).requiredIncidence.map f).sum =
      ((∑ x : Row g E, f (.shared (number x))) + ∑ x : Row g E, f (.shared (number x))) +
        ∑ x : Row g V, f (.external (number x)) := by
  simp only [Wiring.requiredIncidence,Wiring.sharedRefs,Wiring.externalRefs,wiring,
    cells_length,List.map_append,map_cells,List.sum_append,range_cells,sum_cells]

theorem incidence :
    (wiring S h short ext z).incidence.Perm (wiring S h short ext z).requiredIncidence := by
  apply List.perm_iff_count.mpr
  intro a
  rw [count_sum,count_sum,incidence_sum,required_sum]

end SuperlinearMcsp.GraphPackets
