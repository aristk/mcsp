/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnFields

/-!
# Local computation of every output width for a specified layout
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose GlobalPrice
open scoped Classical

variable {V E I X K T S : Type} {L p q g t n d m r b : ℕ}
  {z : T → Tape S L} {ok : T → Prop}

/-- Invariant for a layer before splitting the index for the final lookup. -/
def Layer (z : T → Tape S L) (ok : T → Prop) (n : ℕ) (f : T → Group p V → X) : Prop :=
  Local z ok n (fun i x u ↦ f u (step x i))

theorem Layer.mono {f : T → Group p V → X} (hf : Layer z ok n f) (hn : n ≤ m) :
    Layer z ok m f := Local.mono hf hn

theorem Layer.implies {f : T → Group p V → X} (hf : Layer z ok n f) {ok' : T → Prop}
    (h : ∀ t, ok' t → ok t) : Layer z ok' n f := Local.implies hf h

theorem Layer.lift {f : T → Group p V → X} (hf : Layer z ok n f)
    {T' S' : Type} {z' : T' → Tape S' L} {ok' : T' → Prop}
    (e : T' → T) (s : S → S') (ho : ∀ u, ok' u → ok (e u))
    (hs : ∀ u i x, z' u (s i) x = z (e u) i x) : Layer z' ok' n (f ∘ e) :=
  Local.lift hf e s ho hs

theorem Layer.pre {f : T → Group p V → X} (hf : Layer z ok n f) (b : I → Group p V) :
    Local z ok n (fun i x u ↦ f u (step x (b i))) := Local.pre hf b

theorem Layer.congr {f f' : T → Group p V → X} (hf : Layer z ok n f)
    (h : ∀ u, ok u → f u = f' u) : Layer z ok n f' :=
  Local.congr hf fun _ _ u hu ↦ congrFun (h u hu) _

def line (p q n d m : ℕ) := Fintype.card (Omega n)*m + slotCost p q n d
def paired (p q n d m : ℕ) := mStar d * line p q n d m + mStar d * line p q n d m + 1
def channel (p q n d m : ℕ) := paired p q n d m + 2 * mStar d

def widthCost (p q n d m : ℕ) :=
  let v := line p q n d m
  v + 1 + (v + 1 + (channel p q n d m + 1) + 1)

variable {G : Shape V E p d} {h : p = q + samples n} (C : G.Paint h)
  (u : q = g+t) (hd : 2^t = d) (a : Omega n) (move : Bool)
  {w : T → Width p E} {bits : T → Family.Decisions g d V}
  (hw : Layer z ok m w)
  (hb : ∀ b : PairKey (Group g V) d → PairKey (Group g V) d,
    Local z ok 1 (fun i x t ↦ bits t (step x (b i).1,(b i).2)))

def pairInfo (w : Width p E) (bits : Family.Decisions g d V) (b : PairKey (Group g V) d) :=
  ((leftWidth d (C.wires u hd a) w b,rightWidth d (C.wires u hd a) w b),bits b)

include hw in
theorem side_local (hl : L ≤ g) (b : I → PairKey (Group g V) d) (j : Fin 2) :
    Local z ok (mStar d * line p q n d m) (fun i x t ↦
      pairSlotWidth d (C.wires u hd a) (w t) (step x (b i).1,(b i).2) j) := by
  apply Local.fan
  intro r
  exact (pair_route C u hd a hl b j r).get (w := w) hw

include hw hb in
theorem pair_local (hl : L ≤ g) (b : I → PairKey (Group g V) d) :
    Local z ok (paired p q n d m) (fun i x t ↦
      pairInfo C u hd a (w t) (bits t) (step x (b i).1,(b i).2)) :=
  ((side_local C u hd a hw hl b 0).pair (side_local C u hd a hw hl b 1)).pair
    ((hb id).pre b)

/-- Global decisions have been fixed by the preceding score comparisons. -/
def atLayout (v : ℕ) (w : Width p E) (bits : Family.Decisions g d V) :
    StepData (Mono q d E) (Group g V) d :=
  ⟨monoData d (C.wires u hd) w a, diagonalData d (C.wires u hd) w a,
    leftData d (C.wires u hd) w a, rightData d (C.wires u hd) w a,bits,v⟩

def rawWidth (v : ℕ) (he : 2 ∣ d) (w : Width p E) (bits : Family.Decisions g d V)
    (e : Group g (StepBase V E d)) :=
  (atLayout C u hd a v w bits).raw he move ((frame (G.upper h) u hd move).number e)

def fixedWidth (v : ℕ) (he : 2 ∣ d) (w : Width p E) (bits : Family.Decisions g d V)
    (e : Group g (StepBase V E d)) :=
  rawWidth C u hd a move v he w bits ((frame (G.upper h) u hd move).anchor.symm e)

theorem width_eq [Fintype V] [Fintype E] {v : ℕ} (he : 2 ∣ d)
    (w : Width p E) (bits : Family.Decisions g d V) (ha : C.best u hd w = a)
    (hm : (C.stepData u hd w v bits).move = move) :
    C.stepWidths u hd w v bits he = fixedWidth C u hd a move v he w bits := by
  subst a move
  rfl

theorem coords_symm_step (hl : L ≤ g) (x : Word L) (a : Word g) (i : Fin d) :
    (coords u hd).symm (ShiftLeg.xor (pad g x) a,i) =
      ShiftLeg.xor (pad q x) ((coords u hd).symm (a,i)) :=
  join_step u hl x a ((finCongr hd).symm i)

include hw hb in
theorem width_local (v : ℕ) (he : 2 ∣ d) (hl : L ≤ g) :
    Layer z ok (widthCost p q n d m)
      (fun t ↦ fixedWidth C u hd a move v he (w t) (bits t)) := by
  let splitBase : Group g (StepBase V E d) ≃
      Group g (MonoBase d E) ⊕ Group g (Diagonal V d) ⊕ Group g (PairFields V d) :=
    (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _))
  let f (i : Group g (StepBase V E d)) (x : Word L) (t : T) :=
    rawWidth C u hd a move v he (w t) (bits t) (step x i)
  have cut : Local z ok (widthCost p q n d m) (fun i ↦ f (splitBase.symm i)) := by
    apply Local.branch
    · let b := fun i : Group g (MonoBase d E) ↦ monoNumber u hd i
      refine ((mono_route (z := z) (ok := ok) C u hd a (hl.trans (by omega : g ≤ q)) b).get
        (w := w) hw).congr ?_
      intro i x t _
      change w t (C.monoEdge u hd a ((step x (b i).1.1,(b i).1.2),(b i).2)) =
        w t (C.monoEdge u hd a (monoNumber u hd (step x i)))
      simp only [b,monoNumber,Equiv.coe_fn_mk,step,translate,coords_symm_step u hd hl]
    · apply Local.branch
      · let b (i : Group g (Diagonal V d)) : Diagonal (Group g V) d :=
          (((i.1,i.2.1.1),i.2.1.2),i.2.2)
        exact ((diag_route (z := z) (ok := ok) C u hd a hl b).get (w := w) hw).map
          (fun v ↦ if move then 0 else v)
      · let b (i : Group g (PairFields V d)) : PairKey (Group g V) d :=
          ((i.1,i.2.1.1),i.2.1.2)
        have hc : Local z ok (2*mStar d) (fun i : Group g (PairFields V d) ↦ fun _ _ ↦ i.2.2) :=
          Local.small ((channel_card he).le.trans Nat.lt_two_pow_self.le) _
        exact ((pair_local C u hd a hw hb hl b).pair hc).map (fun p ↦
          channelWidth he move p.1.2 (widthSum p.1.1.1) (widthSum p.1.1.2) v p.2)
  let F := frame (G.upper h) u hd move
  refine (cut.pre (fun i ↦ splitBase (F.anchor.symm i))).congr ?_
  intro i x t _
  simp only [Equiv.symm_apply_apply,f,fixedWidth]
  have hstep : step x (F.anchor.symm i) = F.anchor.symm (step x i) :=
    Prod.ext (Shape.xor_assoc _ _ _).symm rfl
  rw [hstep]

end SuperlinearMcsp.Column
