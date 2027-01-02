/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketFamily

/-!
# An input-independent rule for parallel slots

The old width is recovered from the packet lengths. The fixed slot
numbering permits the original bit order to be reconstructed without an
additional tag or access to a global address.
-/

noncomputable section

namespace SuperlinearMcsp.ParallelRules

open RegularNetwork RegularNetwork.Shape Router WordRead LocalProduct GraphPackets SlotPrice
open scoped Classical

variable {V E L X R : Type} {p d D k n m : ℕ}

variable (hk : D = d*k) (h : 0 < k)

def recover (h : 0 < k) (t : ℕ) (u : Fin k → Bits) : Bits :=
  List.ofFn (toWord (balancedWidth t k) (balancedWidth_sum _ _ h)
    (fun j i ↦ (u j).getD i.val false))

def join (h : 0 < k) (u : Fin k → Bits) : Bits :=
  recover h (∑ j, (u j).length) u

theorem join_pack (t : ℕ) (z : Bus (balancedWidth t k)) :
    join h (fun j ↦ List.ofFn (z j)) =
      List.ofFn (toWord (balancedWidth t k) (balancedWidth_sum _ _ h) z) := by
  simp only [join,List.length_ofFn,balancedWidth_sum _ _ h]
  unfold recover
  exact congrArg (fun y ↦ List.ofFn (toWord (balancedWidth t k) (balancedWidth_sum _ _ h) y))
    (funext fun j ↦ funext fun i ↦ get_ofFn (z j) i false)

def panel (u : Fin D → Bits) (j : Fin d) : Bits :=
  join h (fun t ↦ u (subPort hk (j,t)))

variable (S : Shape V E p d) (w : Width p E)

theorem port (i : Word p) (v : V) (j : Fin d) (t : Fin k) :
    (S.parallelGraph hk).edge i v (subPort hk (j,t)) =
      ((S.edge i v j).1,(S.edge i v j).2,t) := by
  simp [Shape.edge,Shape.incidence,parallelGraph,crossed,Shape.side]

theorem panel_inputs (z : Fields (parallelWidth w k)) (i : Word p) (v : V) :
    panel hk h ((S.parallelGraph hk).inputs (readFields z) i v) =
      S.inputs (readFields (parallelWords w h z)) i v := by
  funext j
  simp only [panel,Shape.inputs,port]
  exact join_pack h (w (S.edge i v j)) (regroup w k z (S.edge i v j))

def factor (F : Factor p d V R) : Factor p D V R := fun i v u ↦ F i v (panel hk h u)

theorem value [CommSemiring R] [Fintype V] [Fintype E] (F : Factor p d V R) :
    (S.parallelGraph hk).eval (parallelWidth w k) (factor hk h F) = S.eval w F := by
  let _ : DecidableEq (E × Fin k) := Classical.typeDecidableEq _
  refine Fintype.sum_equiv (parallelWords w h) _ _ ?_
  intro z
  exact Fintype.prod_congr _ _ fun i ↦ Fintype.prod_congr _ _ fun v ↦
    congrArg (F i v) (panel_inputs hk h S w z i v)

end SuperlinearMcsp.ParallelRules
