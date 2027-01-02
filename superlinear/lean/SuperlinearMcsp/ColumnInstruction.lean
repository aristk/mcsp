/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnGrowth
import SuperlinearMcsp.ExplicitStepPieces

/-!
# Recovering every instruction from local endpoint information
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open Family WordRead GraphPackets
open scoped Classical

variable {V E S X T : Type} {L p q g t n d m s v b : ℕ} [Fintype V] [Fintype E]
  {G : Shape V E p d} {h : p = q + samples n} (C : G.Paint h)
  (u : q = g+t) (hd : 2^t = d) (a : Omega n) (move : Bool)
  (P : PairProtocol (ZMod 2) v) (hd₀ : 4 ≤ d) (he : 2 ∣ d)
  {z : T → Tape S L} {ok : T → Prop} {w : T → Width p E} {bits : T → Decisions g d V}
  (hw : Layer z ok m w)
  (hb : ∀ b : PairKey (Group g V) d → PairKey (Group g V) d,
    Local z ok 1 (fun i x t ↦ bits t (step x (b i).1,(b i).2)))

abbrev SlotOp (d b : ℕ) := Op (groupFactor d) d (nextDegree d) b
abbrev TwoEnds (d : ℕ) := (Fin 2 → Slot (groupFactor d) d) × Fin 2

def monoOp (r : TwoEnds d) (j : Fin 2 → Fin (nextDegree d)) (k : Fin 2) : SlotOp d b :=
  .inl (some (r.1 k,.inr (j k)))

def diagOp (r : TwoEnds d) (j : Fin 2 → Fin (nextDegree d)) (k : Fin 2) : SlotOp d b :=
  .inl (if move then if k = 0 then some (r.1 0,.inl (r.1 1)) else none
    else some (r.1 k,.inr (j (if k = r.2 then 0 else 1))))

def pairOp (r : PairDesk.Row d → ℕ × TwoEnds d) (hr : ∀ i, (r i).1 < 2 ^ b)
    (high : Bool) (j : Channel d → Fin 2 → Fin (nextDegree d)) (k : PairDesk.Leg d) :
    SlotOp d b :=
  let key : PairDesk.Key d b := (⟨fun i ↦ (r i).1,hr⟩,move,high)
  let flip (i : PairDesk.Leg d) := turn (r i.1).2.2 i.2
  .inr ((Function.partialInv (PairDesk.anchor hd₀) (k.1,flip k)).map fun y ↦
    (key,y,fun i ↦ some ((r i.1).2.1 (flip i)),pin (PairDesk.book P hd₀ he key).leg j y))

set_option synthInstance.maxSize 512

def pieceAt (w : Width p E) (hw : ∀ i, w i < 2 ^ b) (bits : Decisions g d V) :=
  (C.explicit_pieces u hd a w P hd₀ he hw bits move).tag (newPort u hd move he (G.upper h))

def expected (w : Width p E) (hw : ∀ i, w i < 2 ^ b) (bits : Decisions g d V)
    (s : Anchors V E q g d) : SlotOp d b :=
  let j := newPort u hd move he (G.upper h)
  match s with
  | .inl (i,k) => monoOp (oldInfo C u hd a move (C.monoEdge u hd a i)) (j (.inl i)) k
  | .inr (.inl (i,k)) => diagOp move (oldInfo C u hd a move (C.diagEdge u hd a i))
      (j (.inr (.inl i))) k
  | .inr (.inr (i,k)) => pairOp move P hd₀ he (pairData C u hd a move w i)
      (fun r ↦ hw (C.ordered u hd a i r)) (bits i) (fun c ↦ j (.inr (.inr (i,c)))) k

set_option maxHeartbeats 600000 in
theorem piece_eq (w : Width p E) (hw : ∀ i, w i < 2 ^ b) (bits : Decisions g d V)
    (i : Anchors V E q g d) :
    pieceAt C u hd a move P hd₀ he w hw bits ((C.anchors u hd a).symm i) =
      expected C u hd a move P hd₀ he w hw bits i := by
  have ha (e : End p E) : pieceAt C u hd a move P hd₀ he w hw bits e =
      expected C u hd a move P hd₀ he w hw bits (C.anchors u hd a e) := by
    change (C.explicit_pieces u hd a w P hd₀ he hw bits move).tag _ e = _
    unfold explicit_pieces
    simp only [ExplicitPiece.reindex]
    generalize C.anchors u hd a e = j
    rcases j with ⟨i,k⟩|(⟨i,k⟩|⟨i,k⟩) <;> rfl
  rw [ha,Equiv.apply_symm_apply]

variable (hB : ∀ t i, w t i < 2 ^ b)

include hw hb in
theorem expected_local (hl : L ≤ g) :
    Local z ok (anchorCost p q n d m) (fun i x t ↦
      expected C u hd a move P hd₀ he (w t) (hB t) (bits t) (atAnchor x i)) := by
  let old := fun _ : T ↦ oldInfo C u hd a move
  have ho : Layer z ok (oldCost p q n d) old := old_local C u hd a move hl
  apply Local.branch
  · let f := fun i : Mono q d E × Fin 2 ↦ i.1
    have hh := (mono_route (z := z) (ok := ok) C u hd a (hl.trans (by omega : g ≤ q)) f).get
      (w := old) ho
    exact ((hh.pair (mono_ports u hd move he (G.upper h) hl f)).pair
      (Local.fin Prod.snd)).map (fun r ↦ monoOp r.1.1 r.1.2 r.2)
  apply Local.branch
  · let f := fun i : Diagonal (Group g V) d × Fin 2 ↦ i.1
    have hh := (diag_route (z := z) (ok := ok) C u hd a hl f).get (w := old) ho
    exact ((hh.pair (diag_ports u hd move he (G.upper h) f)).pair
      (Local.fin Prod.snd)).map (fun r ↦ diagOp move r.1.1 r.1.2 r.2)
  · let f := fun i : PairKey (Group g V) d × PairDesk.Leg d ↦ i.1
    have hk : Fintype.card (PairDesk.Leg d) ≤ 2^(2*mStar d*2) :=
      le_trans (by simp [PairDesk.Leg,PairDesk.Row]) Nat.lt_two_pow_self.le
    have h₁ := (pair_data C u hd a move hw hl f).pair ((hb id).pre f)
    have h₂ := (h₁.pair (pair_ports u hd move he (G.upper h) f)).pair (Local.small hk Prod.snd)
    apply h₂.determines
    intro i j x t u' _ _ eq
    obtain ⟨eq,hk⟩ := Prod.mk.inj eq
    obtain ⟨eq,hj⟩ := Prod.mk.inj eq
    obtain ⟨hr,hh⟩ := Prod.mk.inj eq
    exact show pairOp move P hd₀ he _ _ _ _ _ = pairOp move P hd₀ he _ _ _ _ _ from
      by congr 1

include hw hb in
theorem instructions (hl : L ≤ g) :
    Layer z ok (fromTagsCost p q n d m)
      (fun t v s ↦ pieceAt C u hd a move P hd₀ he (w t) (hB t) (bits t)
        ((chart G (C.grouping u hd a move)).symm ⟨v,s⟩)) := by
  refine slots_local C u hd a move hl (f := fun t ↦
    pieceAt C u hd a move P hd₀ he (w t) (hB t) (bits t)) ?_
  refine ends_local C u hd a hl
    (expected_local C u hd a move P hd₀ he hw hb hB hl |>.congr ?_)
  intro i x t _
  exact (piece_eq C u hd a move P hd₀ he (w t) (hB t) (bits t) _).symm

end SuperlinearMcsp.Column
