/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnAnchor

/-!
# The port numbers supplied to a local instruction
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open scoped Classical

variable {V E I X T S : Type} {L p q g t n d m b v : ℕ}
  {z : T → Tape S L} {ok : T → Prop}
  {G : Shape V E p d} {h : p = q + samples n} (C : G.Paint h)
  (u : q = g+t) (hd : 2^t = d) (a : Omega n) (move : Bool)
  [Fintype V] [Fintype E] (he : 2 ∣ d)

def newPort (A : Shape V E q d) (i : StepFields V E q g d) (k : Fin 2) :=
  ((Paint.next u hd A he move).port (((frame A u hd move).reorder i).2,k)).2

variable (A : Shape V E q d)

theorem mono_ports (hl : L ≤ g) (f : I → Mono q d E) :
    Local z ok (2 * nextDegree d) (fun i x _ ↦ newPort u hd move he A (.inl (atMono x (f i)))) := by
  apply Local.fan
  intro k
  refine (Local.fin (z := z) (ok := ok)
    (fun i ↦ newPort u hd move he A (.inl (f i)) k)).congr ?_
  intro i x t _
  have low : (coords u hd (step x (f i).1.1).1).2 = (coords u hd (f i).1.1.1).2 := by
    exact congrArg (finCongr hd) (congrArg Prod.snd (split_step u hl x (f i).1.1.1))
  have eq : ((frame A u hd move).reorder (.inl (atMono x (f i)))).2 =
      ((frame A u hd move).reorder (.inl (f i))).2 := by
    change Sum.inl ((((coords u hd (step x (f i).1.1).1).2,(f i).1.1.2),(f i).1.2),(f i).2) =
      (Sum.inl ((((coords u hd (f i).1.1.1).2,(f i).1.1.2),(f i).1.2),(f i).2) : StepBase V E d)
    rw [low]
  unfold newPort
  rw [eq]

theorem diag_ports (f : I → Diagonal (Group g V) d) :
    Local z ok (2 * nextDegree d)
      (fun i x _ ↦ newPort u hd move he A (.inr (.inl (atDiag x (f i))))) := by
  apply Local.fan
  intro k
  exact Local.fin (fun i ↦ newPort u hd move he A (.inr (.inl (f i))) k)

theorem pair_ports (f : I → PairKey (Group g V) d) :
    Local z ok (2*mStar d * (2 * nextDegree d))
      (fun i x _ ↦ fun c ↦ newPort u hd move he A (.inr (.inr (atPair x (f i),c)))) := by
  rw [← channel_card he]
  apply Local.vector
  intro c
  apply Local.fan
  intro k
  exact Local.fin (fun i ↦ newPort u hd move he A (.inr (.inr (f i,c))) k)

def pairDataCost (p q n d m : ℕ) :=
  2*mStar d * (line p q n d m + line p q n d (oldCost p q n d))

variable {w : T → Width p E} (hw : Layer z ok m w)

def pairData (w : Width p E) (i : PairKey (Group g V) d) (j : PairDesk.Row d) :=
  (C.measures u hd a w i j,oldInfo C u hd a move (C.ordered u hd a i j))

include hw in
omit [Fintype V] [Fintype E] in
theorem pair_data (hl : L ≤ g) (f : I → PairKey (Group g V) d) :
    Local z ok (pairDataCost p q n d m)
      (fun i x t ↦ pairData C u hd a move (w t) (atPair x (f i))) := by
  unfold pairDataCost
  rw [show 2*mStar d = Fintype.card (PairDesk.Row d) by simp [PairDesk.Row]]
  apply Local.vector
  intro j
  have hr := pair_route (z := z) (ok := ok) C u hd a hl f j.1 j.2
  exact (hr.get (w := w) hw).pair (hr.get (w := fun _ ↦ oldInfo C u hd a move)
    (old_local C u hd a move hl))

end SuperlinearMcsp.Column
