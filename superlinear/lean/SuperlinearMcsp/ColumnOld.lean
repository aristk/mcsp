/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnWidths

/-!
# Local numbering of the old ends of a compression step
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open scoped Classical

variable {V E I X T S : Type} {L p q g t n d m : ℕ}
  {z : T → Tape S L} {ok : T → Prop}
  {G : Shape V E p d} {h : p = q + samples n} (C : G.Paint h)
  (u : q = g+t) (hd : 2^t = d) (a : Omega n) (move : Bool)

abbrev Kind (d : ℕ) := (Bool ⊕ Fin 2) × Fin (mStar d)

def kind (e : Group p E) : Kind d := ((C.slots a e).1.2,(C.slots a e).2)
def kindCost (p q n : ℕ) := pairCost p q n + samples n

theorem kind_local (hl : L ≤ q) :
    Layer z ok (kindCost p q n) (fun _ ↦ kind C a) := by
  let v (i : Group p E) := ((grid h i.1).1,i.2)
  have hc := (number_local (z := z) (ok := ok) C a v).pair
    (Local.coded (omegaCode n) (fun i ↦ (grid h i.1).2))
  refine (hc.map (fun v ↦ v.1 v.2)).congr ?_
  intro i x t _
  simp only [kind,slots,Equiv.trans_apply,Equiv.coe_fn_mk,edgeGrid,step,translate,
    grid_step h hl,v,Prod.mk.eta]

theorem mobile_local (hl : L ≤ q) :
    Layer z ok (kindCost p q n) (fun _ ↦ C.mobile a) := by
  refine (Local.map (kind_local (z := z) (ok := ok) C a hl)
    (fun v ↦ if (typeOf.symm v.1).1 then (0 : Fin 2) else 1)).congr ?_
  intro i x t _
  have hx := congrArg Prod.fst (C.shade_slot a (step x i))
  dsimp only [kind,mobile] at hx ⊢
  rw [hx]
  rfl

def groupSlotCost (q n d : ℕ) := paintCost q n + samples n + (d+d)

theorem groupSlot_local (hl : L ≤ g) :
    Layer z ok (groupSlotCost q n d) (fun _ v ↦ (C.grouping u hd a move v).2) := by
  let v (i : Group p V) := ((grid h i.1).1,i.2)
  let r (i : Group p V) := position u hd V (v i)
  let G' := (G.upper h).reduced u
  have hc := ((index_local (z := z) (ok := ok) C a v).pair
    (Local.coded (omegaCode n) (fun i ↦ (grid h i.1).2))).pair
      ((Local.fin (fun i ↦ (r i).2)).pair (Local.fin (fun i ↦ (G'.neighbor (r i)).2)))
  refine (hc.map (fun y ↦
    let l := y.1.1 y.1.2
    localLabels d (if move && l.1 then y.2.2 else y.2.1,l))).congr ?_
  intro i x t _
  have hx : edgeGrid V h (step x i) = (step x (v i),(grid h i.1).2) := by
    simp only [edgeGrid,Equiv.coe_fn_mk,step,translate,grid_step h (hl.trans (by omega : g ≤ q)),v]
  simp only [grouping,Equiv.trans_apply,hx,enumerate,Equiv.coe_fn_mk,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply,travel,Equiv.prodAssoc_apply,position_step u hd hl]
  split <;> simp only [neighbor_step,r,G']

def oldCost (p q n d : ℕ) := 2 * (groupSlotCost q n d + d) + kindCost p q n

/-- Both old slots and the mobile end of one old wire. -/
def oldInfo (e : Group p E) :=
  ((fun k : Fin 2 ↦ (chart G (C.grouping u hd a move) (e,k)).2),C.mobile a e)

theorem old_local (hl : L ≤ g) :
    Layer z ok (oldCost p q n d) (fun _ ↦ oldInfo C u hd a move) := by
  refine Local.pair ?_ (mobile_local C a (hl.trans (by omega : g ≤ q)))
  apply Local.fan
  intro k
  let v (i : Group p E) := G.endPort (i,k)
  refine (((groupSlot_local (z := z) (ok := ok) C u hd a move hl).pre
    (fun i ↦ (v i).1)).pair (Local.fin (fun i ↦ (v i).2))).congr ?_
  intro i x t _
  change _ = ((C.grouping u hd a move (G.endPort (step x i,k)).1).2,
    (G.endPort (step x i,k)).2)
  rw [port_step]

end SuperlinearMcsp.Column
