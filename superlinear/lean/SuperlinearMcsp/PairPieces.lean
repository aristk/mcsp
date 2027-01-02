/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PairReads

/-!
# Local records implement a pair, one occurrence for each Boolean choice
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct LocalChart
open scoped Classical

variable {V E R : Type} {p d n q g t v b D : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

open PairDesk

variable [CommSemiring R] (P : PairProtocol R v)
variable (z : PairKey (Group g V) d)

def resultAt (high : Bool) (x : Cut w) :=
  result P (C.measures u hd a w z) high (C.fields u hd a w z x)

theorem agree_pair (x : Cut w) :
    (∑ high, C.resultAt u hd a w P z high x) =
      ∏ i : Row d, agree R w x (C.pairEdge u hd a z i.1 i.2) := by
  refine Eq.trans (PairDesk.identity P (C.measures u hd a w z) (C.fields u hd a w z x)) ?_
  apply Fintype.prod_congr
  intro i
  exact (C.orient a w x _).symm

theorem pair_piece (hd₀ : 4 ≤ d) (he : 2 ∣ d) (hw : ∀ i, w i < 2 ^ b) (move high : Bool) :
    Piece (D := D) (PairDesk.run (b := b) P hd₀ he) (C.reads u hd a w move)
      (C.pairAt u hd a z move) (pairSites (S := S) (h := h) u move z)
      (C.pairCost u hd a w he v move high z) (C.resultAt u hd a w P z high) := by
  let G := (S.upper h).reduced u
  have hh := PairDesk.place (D := D) P hd₀ he (C.reads u hd a w move)
    (C.measures u hd a w z) (fun i ↦ hw (C.ordered u hd a z i)) move high
    z.1 (G.go z.1 z.2.1.2) (G.go z.1 z.2.1.1) (C.fields u hd a w z)
    (C.pair_read u hd a w z move)
  refine hh.reindex (C.flips u hd a z) ?_
  intro i
  exact (congrArg (C.pairAt u hd a z move) (C.flip_twice u hd a z i)).symm.trans
    (C.pair_at u hd a z move (C.flipEnd u hd a z i))

end SuperlinearMcsp.RegularNetwork.Shape.Paint
