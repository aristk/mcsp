/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnOld
import SuperlinearMcsp.StepPieces

/-!
# From the three anchor types back to every original end
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open scoped Classical

variable {V E I X T S : Type} {L p q g t n d m : ℕ}
  {z : T → Tape S L} {ok : T → Prop}
  {G : Shape V E p d} {h : p = q + samples n} (C : G.Paint h)
  (u : q = g+t) (hd : 2^t = d) (a : Omega n)

def atMono (x : Word L) (v : Mono q d E) : Mono q d E :=
  ((step x v.1.1,v.1.2),v.2)
def atDiag (x : Word L) (v : Diagonal (Group g V) d) : Diagonal (Group g V) d :=
  ((step x v.1.1,v.1.2),v.2)
def atPair (x : Word L) (v : PairKey (Group g V) d) : PairKey (Group g V) d :=
  (step x v.1,v.2)

def atAnchor (x : Word L) : Anchors V E q g d → Anchors V E q g d :=
  Sum.map (Prod.map (atMono x) id) (Sum.map (Prod.map (atDiag x) id) (Prod.map (atPair x) id))

def labelEnd (i : Separated (Mono q d E) (Group g V) d) (k : Fin 2) :
    Anchors V E q g d :=
  match i with
  | .inl j => .inl (j,k)
  | .inr (.inl j) => .inr (.inl (j,k))
  | .inr (.inr (j,l)) => .inr (.inr (j,l,k))

def forKind (A : Shape V E q d) (e : Group q E) (k : Fin 2) (l : Kind d) :
    Anchors V E q g d :=
  labelEnd (Sum.map id (crossToSeparated d) (classify u hd A ((e,l.1),l.2))) k

theorem forKind_step (hl : L ≤ g) (x : Word L) (A : Shape V E q d)
    (e : Group q E) (k : Fin 2) (l : Kind d) :
    forKind u hd A (step x e) k l = atAnchor x (forKind u hd A e k l) := by
  rcases l with ⟨b|b,r⟩
  · rfl
  · simp only [forKind,classify_cross,portNumber_step u hd hl,Sum.map_inr,crossToSeparated]
    split_ifs <;> rfl

theorem anchor_eq (e : Group p E) (k : Fin 2) :
    C.anchors u hd a (e,k) =
      forKind u hd (G.upper h) ((grid h e.1).1,e.2) k (kind C a e) := by
  change _ = labelEnd (C.byType u hd a e) k
  let f (z : Separated (Mono q d E) (Group g V) d) :=
    ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _)
        ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr
          (Equiv.refl _) (Equiv.prodAssoc _ _ _))))) (z,k)
  change f (C.byType u hd a e) = _
  cases C.byType u hd a e with
  | inl i => rfl
  | inr i => cases i <;> rfl

def fromKindCost (p q n d m : ℕ) := Fintype.card (Kind d)*m + kindCost p q n

/-- All four color combinations and all within-bundle ranks are included
in the fixed list of alternatives. The local coloring selects the entry. -/
theorem ends_local (hl : L ≤ g) {f : T → End p E → X}
    (hf : Local z ok m (fun i x t ↦ f t ((C.anchors u hd a).symm (atAnchor x i)))) :
    Local z ok (fromKindCost p q n d m) (fun i : End p E ↦ fun x t ↦ f t (step x i.1,i.2)) := by
  let b (i : End p E) (k : Kind d) :=
    forKind u hd (G.upper h) ((grid h i.1.1).1,i.1.2) i.2 k
  have hh := (kind_local (z := z) (ok := ok) C a (hl.trans (by omega : g ≤ q))).pre
    (fun i : End p E ↦ i.1)
  refine (Local.select (F := fun i x t k ↦ f t ((C.anchors u hd a).symm (atAnchor x (b i k))))
    (fun k ↦ hf.pre (fun i ↦ b i k)) hh).congr ?_
  intro i x t _
  apply congrArg (f t)
  apply (C.anchors u hd a).injective
  rw [Equiv.apply_symm_apply,anchor_eq]
  unfold b
  rw [← forKind_step u hd hl]
  simp only [step,translate,grid_step h (hl.trans (by omega : g ≤ q))]

def fromEndsCost (q n d m : ℕ) :=
  groupFactor d*d * (Fintype.card (Omega n)*m + parentCost q n d)

theorem slots_local (move : Bool) (hl : L ≤ g) {f : T → End p E → X}
    (hf : Local z ok m (fun i : End p E ↦ fun x t ↦ f t (step x i.1,i.2))) :
    Layer z ok (fromEndsCost q n d m) (fun t v s ↦
      f t ((chart G (C.grouping u hd a move)).symm ⟨v,s⟩)) := by
  unfold fromEndsCost
  rw [show groupFactor d*d = Fintype.card (Slot (groupFactor d) d) by simp [Slot]]
  apply Local.vector
  intro s
  let read (t : T) (v : Group p V) := f t (G.endPort.symm (v,s.2))
  have hr : Layer z ok m read := by
    refine (hf.pre (fun i ↦ G.endPort.symm (i,s.2))).congr ?_
    intro i x t _
    unfold read
    rw [end_step]
  exact (parent_route C u hd a move hl id (fun _ ↦ s.1)).get (w := read) hr

end SuperlinearMcsp.Column
