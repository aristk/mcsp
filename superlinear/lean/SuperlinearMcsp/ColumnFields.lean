/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnColor
import SuperlinearMcsp.StepLabel

/-!
# Selecting antecedents of a slot by their local ordinals
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose
open scoped Classical

variable {V E I I' K X Y T S : Type} {L p q g t n d m r b : ℕ}
  {z : T → Tape S L} {ok : T → Prop}

theorem Local.branch {f : I ⊕ I' → Word L → T → X}
    (h₁ : Local z ok n (fun i ↦ f (.inl i)))
    (h₂ : Local z ok m (fun i ↦ f (.inr i))) :
    Local z ok ((n+1)+(m+1)) f := by
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  let c := LocalChart.choice (ListCode.word n) (ListCode.word m)
  let padL (i : I) := Fin.append (Fin.append (p.src i) (fun _ : Fin 1 ↦ (none : Query S L)))
    (fun _ : Fin (m+1) ↦ none)
  let padR (i : I') := Fin.append (fun _ : Fin (n+1) ↦ none)
    (Fin.append (q.src i) (fun _ : Fin 1 ↦ (none : Query S L)))
  choose v hv using fun k ↦ Weighted.to_fn _ (c.width k)
  let e := Fin.castLEEmb (show Fintype.card (Fin ((n+1)+(m+1)) → Bool) ≤
      2^((n+1)+(m+1)) by simp)
  let label (i : I ⊕ I') := e (Fintype.equivFin _ (v (Sum.map p.tag q.tag i)))
  have help (i j : I ⊕ I') (he : label i = label j) :
      Sum.map p.tag q.tag i = Sum.map p.tag q.tag j :=
    c.unique (((hv _).symm.trans
      (congrArg List.ofFn ((Fintype.equivFin _).injective (e.injective he)))).trans (hv _))
  refine ⟨⟨label,Sum.elim padL padR⟩,?_⟩
  intro i j x u v hu hv he
  have e := help _ _ he.1
  cases i <;> cases j <;> simp only [Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,
    reduceCtorEq] at e
  · apply hp _ _ _ _ _ hu hv
    refine ⟨e,fun k ↦ ?_⟩
    simpa only [Sum.elim_inl,padL,Fin.append_left] using
      he.2 ((k.castAdd 1).castAdd (m+1))
  · apply hq _ _ _ _ _ hu hv
    refine ⟨e,fun k ↦ ?_⟩
    simpa only [Sum.elim_inr,padR,Fin.append_right,Fin.append_left] using
      he.2 (Fin.natAdd (n+1) (k.castAdd 1))

/-- The selected old position is a fixed translation of one of K candidates.
Only the ordinal, never the address of the candidate, goes to the table. -/
def Route (z : T → Tape S L) (ok : T → Prop) (n : ℕ) (K : Type)
    (f : I → Word L → T → Group p V) : Prop :=
  ∃ (a : I → K → Group p V) (b : I → Word L → T → K),
    Local z ok n b ∧ ∀ i x u, ok u → f i x u = step x (a i (b i x u))

namespace Route

variable {f : I → Word L → T → Group p V}

theorem get [Fintype K] (hr : Route z ok n K f)
    {w : T → Group p V → X} (hw : Local z ok m (fun i x u ↦ w u (step x i))) :
    Local z ok (Fintype.card K*m+n) (fun i x u ↦ w u (f i x u)) := by
  obtain ⟨a,b,hb,he⟩ := hr
  have hh : ∀ k, Local z ok m (fun i x u ↦ w u (step x (a i k))) :=
    fun k ↦ hw.pre (fun i ↦ a i k)
  exact (Local.select (F := fun i x u k ↦ w u (step x (a i k))) hh hb).congr
    fun i x u hu ↦ congrArg (w u) (he i x u hu).symm

theorem over (hr : Route z ok n K f) (s : I → Group p V → Group q E)
    (hs : ∀ i (x : Word L) v, s i (step x v) = step x (s i v)) :
    Route z ok n K (fun i x u ↦ s i (f i x u)) := by
  obtain ⟨a,b,hb,he⟩ := hr
  exact ⟨fun i k ↦ s i (a i k),b,hb,fun i x u hu ↦
    (congrArg (s i) (he _ _ _ hu)).trans (hs _ _ _)⟩

theorem pre (hr : Route z ok n K f) (s : I' → I) :
    Route z ok n K (fun i ↦ f (s i)) := by
  obtain ⟨a,b,hb,he⟩ := hr
  exact ⟨fun i ↦ a (s i),_,hb.pre s,fun i ↦ he (s i)⟩

theorem congr (hr : Route z ok n K f) {g : I → Word L → T → Group p V}
    (h : ∀ i x u, ok u → f i x u = g i x u) : Route z ok n K g := by
  obtain ⟨a,b,hb,he⟩ := hr
  exact ⟨a,b,hb,fun i x u hu ↦ (h _ _ _ hu).symm.trans (he _ _ _ hu)⟩

end Route

variable {G : Shape V E p d} {h : p = q + samples n} (C : G.Paint h)
  (u : q = g+t) (hd : 2^t = d) (a : Omega n)

def slotCost (p q n d : ℕ) := pairCost p q n + (4 + mStar d)

theorem slots_route (hl : L ≤ q) (e : I → Group q E) (j : I → Bool ⊕ Fin 2)
    (r : I → Fin (mStar d)) :
    Route z ok (slotCost p q n d) (Omega n)
      (fun i x _ ↦ (C.slots a).symm ((step x (e i),j i),r i)) := by
  have hj : Local z ok 4 (fun i _ _ ↦ j i) :=
    Local.small (by rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_fin];decide) j
  have hk := ((number_local C a e).pair (hj.pair (Local.fin r))).map
    (fun l ↦ l.1.symm l.2)
  refine ⟨fun i k ↦ (edgeGrid E h).symm (e i,k),_,hk,?_⟩
  intro i x v _
  exact grid_symm_step h hl x (e i) _

theorem mono_route (hl : L ≤ q) (w : I → Mono q d E) :
    Route z ok (slotCost p q n d) (Omega n)
      (fun i x _ ↦ C.monoEdge u hd a ((step x (w i).1.1,(w i).1.2),(w i).2)) := by
  refine (slots_route (z := z) (ok := ok) C a hl (fun i ↦ (w i).1.1)
    (fun i ↦ .inl (w i).1.2) (fun i ↦ (w i).2)).congr ?_
  intro i x v _
  apply (C.wires u hd a).injective
  rw [mono_edge,wires,Equiv.trans_apply,Equiv.apply_symm_apply,classify_same]

theorem cross_route (hl : L ≤ g) (w : I → Group g V) (j k : I → Fin d)
    (r : I → Fin (mStar d)) :
    Route z ok (slotCost p q n d) (Omega n)
      (fun i x _ ↦ (C.wires u hd a).symm (.inr (((step x (w i),j i),k i),r i))) := by
  let A := G.upper h
  let y (i : I) := (A.portNumber u hd).symm ((w i,j i),k i)
  refine (slots_route (z := z) (ok := ok) C a (hl.trans (by omega : g ≤ q)) (fun i ↦ (y i).1)
    (fun i ↦ .inr (y i).2) r).congr ?_
  intro i x v _
  apply (C.wires u hd a).injective
  rw [Equiv.apply_symm_apply,wires,Equiv.trans_apply,Equiv.apply_symm_apply,classify_cross]
  have hx : (G.upper h).portNumber u hd (step x (y i).1,(y i).2) =
      ((step x (w i),j i),k i) := by
    rw [portNumber_step u hd hl]
    simp only [y,A,Prod.mk.eta,Equiv.apply_symm_apply]
  rw [hx]

theorem diag_route (hl : L ≤ g) (w : I → Diagonal (Group g V) d) :
    Route z ok (slotCost p q n d) (Omega n)
      (fun i x _ ↦ C.diagEdge u hd a ((step x (w i).1.1,(w i).1.2),(w i).2)) := by
  refine (cross_route (z := z) (ok := ok) C u hd a hl (fun i ↦ (w i).1.1)
    (fun i ↦ (w i).1.2) (fun i ↦ (w i).1.2) (fun i ↦ (w i).2)).congr ?_
  intro i x v _
  apply (C.wires u hd a).injective
  rw [Equiv.apply_symm_apply,diag_edge]

theorem pair_route (hl : L ≤ g) (w : I → PairKey (Group g V) d)
    (j : Fin 2) (r : Fin (mStar d)) :
    Route z ok (slotCost p q n d) (Omega n)
      (fun i x _ ↦ C.pairEdge u hd a (step x (w i).1,(w i).2) j r) := by
  let b (i : I) := (w i).2.val
  fin_cases j
  · refine (cross_route (z := z) (ok := ok) C u hd a hl (fun i ↦ (w i).1)
      (fun i ↦ (b i).1) (fun i ↦ (b i).2) (fun _ ↦ r)).congr ?_
    intro i x v _
    apply (C.wires u hd a).injective
    rw [Equiv.apply_symm_apply]
    exact (C.first_edge u hd a (step x (w i).1,(w i).2) r).symm
  · refine (cross_route (z := z) (ok := ok) C u hd a hl (fun i ↦ (w i).1)
      (fun i ↦ (b i).2) (fun i ↦ (b i).1) (fun _ ↦ r)).congr ?_
    intro i x v _
    apply (C.wires u hd a).injective
    rw [Equiv.apply_symm_apply]
    exact (C.second_edge u hd a (step x (w i).1,(w i).2) r).symm

section Parents

theorem travel_step (G : Shape V E g d) (move : Bool) (x : Word L)
    (v : Group g V) (i : Fin d) (j : Shades d) :
    (travel G move).symm ((step x v,i),j) =
      let w := (travel G move).symm ((v,i),j)
      ((step x w.1.1,w.1.2),w.2) := by
  by_cases h : (move && j.1) = true
  · simp only [travel,Equiv.coe_fn_symm_mk,h,ite_true,neighbor_step]
  · simp only [travel,Equiv.coe_fn_symm_mk,h,Bool.false_eq_true,ite_false]

def occupant (G : Shape V E q d) (u : q = g+t) (hd : 2^t = d) (move : Bool)
    (v : Group g V) (k : Fin (groupFactor d)) :=
  let w := (localLabels d).symm k
  let y := (travel (G.reduced u) move).symm ((v,w.1),w.2)
  ((position u hd V).symm y.1,y.2)

theorem occupant_step (G : Shape V E q d) (u : q = g+t) (hd : 2^t = d) (move : Bool)
    (hl : L ≤ g) (x : Word L) (v : Group g V) (k : Fin (groupFactor d)) :
    occupant G u hd move (step x v) k =
      (step x (occupant G u hd move v k).1,(occupant G u hd move v k).2) := by
  simp only [occupant,travel_step,position_symm_step u hd hl,Prod.mk.eta]

variable (move : Bool)

theorem occupant_eq (v : Group g V) (k : Fin (groupFactor d)) :
    (C.grouping u hd a move).symm (v,k) =
      let y := occupant (G.upper h) u hd move v k
      (edgeGrid V h).symm (y.1,(singleIndex _ (C.shade_count a y.1)).symm y.2) := rfl

def parentCost (q n d : ℕ) := paintCost q n + 4*mStar d

theorem parent_route (hl : L ≤ g) (v : I → Group g V) (k : I → Fin (groupFactor d)) :
    Route z ok (parentCost q n d) (Omega n)
      (fun i x _ ↦ (C.grouping u hd a move).symm (step x (v i),k i)) := by
  let y (i : I) := occupant (G.upper h) u hd move (v i) (k i)
  have hc : Fintype.card (Shades d) ≤ 2^(4*mStar d) := by
    refine le_trans ?_ Nat.lt_two_pow_self.le
    simp only [Shades,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin];omega
  have hh := ((index_local (z := z) (ok := ok) C a (fun i ↦ (y i).1)).pair
    (Local.small hc (fun i ↦ (y i).2))).map (fun r ↦ r.1.symm r.2)
  refine ⟨fun i j ↦ (edgeGrid V h).symm ((y i).1,j),_,hh,?_⟩
  intro i x t _
  dsimp only
  rw [occupant_eq]
  simp only [occupant_step _ u hd _ hl,grid_symm_step h (hl.trans (by omega : g ≤ q)),y]

end Parents

end SuperlinearMcsp.Column
