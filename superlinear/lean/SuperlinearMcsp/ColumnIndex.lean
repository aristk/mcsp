/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnPlan
import SuperlinearMcsp.TermTape

/-!
# Translations of the surviving copy digits and the order of the choices
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router ShiftLeg RegularNetwork Shape BundleIndex GlobalDecompose
open scoped Classical

variable {V E I X T S : Type} {L p q g t n d : ℕ}

def pad (p : ℕ) (x : Word L) : Word p :=
  if h : L ≤ p then join (show p = L + (p-L) by omega) (x,0) else 0

def step (x : Word L) (v : Group p V) := translate (pad p x) v

@[simp] theorem pad_same (x : Word L) : pad L x = x := by
  apply Fin.ext
  simp [pad,join_val]

@[simp] theorem step_same (x : Word L) (v : V) : step x ((0 : Word L),v) = (x,v) := by
  simp [step]

theorem pad_val (h : L ≤ p) (x : Word L) : (pad p x).val = 2^(p-L)*x.val := by
  simp only [pad,dite_eq_left h,join_val,Fin.val_zero,zero_add]

theorem pad_join (h : p = q+t) (hl : L ≤ q) (x : Word L) :
    pad p x = join h (pad q x,0) := by
  apply Fin.ext
  rw [join_val,pad_val hl,pad_val (show L ≤ p by omega),show p-L=t+(q-L) by omega,
    pow_add,Fin.val_zero,zero_add,mul_assoc]

theorem split_step (h : p = q+t) (hl : L ≤ q) (x : Word L) (a : Word p) :
    (join h).symm (xor (pad p x) a) =
      (xor (pad q x) ((join h).symm a).1,((join h).symm a).2) := by
  rw [pad_join h hl,split_shift h]
  simp [xor_comm (0 : Word t)]

theorem join_step (h : p = q+t) (hl : L ≤ q) (x : Word L) (i : Word q) (j : Word t) :
    join h (xor (pad q x) i,j) = xor (pad p x) (join h (i,j)) := by
  apply (join h).symm.injective
  simp only [split_step h hl,Equiv.symm_apply_apply]

theorem position_step (u : q = g+t) (hd : 2^t = d) (hl : L ≤ g) (x : Word L)
    (v : Group q V) :
    position u hd V (step x v) =
      (step x (position u hd V v).1,(position u hd V v).2) := by
  simp only [position,Equiv.coe_fn_mk,coords,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    step,translate,split_step u hl]
  rfl

theorem position_symm_step (u : q = g+t) (hd : 2^t = d) (hl : L ≤ g) (x : Word L)
    (v : Group g V) (i : Fin d) :
    (position u hd V).symm (step x v,i) = step x ((position u hd V).symm (v,i)) := by
  apply (position u hd V).injective
  rw [position_step u hd hl,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

variable (G : Shape V E p d)

theorem port_step (x : Word L) (e : Group p E) (i : Fin 2) :
    G.endPort (step x e,i) = (step x (G.endPort (e,i)).1,(G.endPort (e,i)).2) := by
  rw [endPort_at,endPort_at]
  simp only [step,translate,translate_side]

theorem end_step (x : Word L) (v : Group p V) (i : Fin d) :
    G.endPort.symm (step x v,i) =
      (step x (G.endPort.symm (v,i)).1,(G.endPort.symm (v,i)).2) := by
  apply G.endPort.injective
  rw [port_step,Prod.mk.eta,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem edge_step (x : Word L) (v : Group p V) (i : Fin d) :
    G.edge (step x v).1 v.2 i = step x (G.edge v.1 v.2 i) :=
  congrArg Prod.fst (end_step G x v i)

theorem neighbor_step (x : Word L) (v : Group p V) (i : Fin d) :
    G.neighbor (step x v,i) = (step x (G.neighbor (v,i)).1,(G.neighbor (v,i)).2) := by
  obtain ⟨⟨e,k⟩,he⟩ := G.endPort.surjective (v,i)
  have he' := port_step G x e k
  rw [he] at he'
  rw [← he',neighbor_end,← he,neighbor_end,port_step]

theorem portNumber_step {A : Shape V E q d} (u : q = g+t) (hd : 2^t = d)
    (hl : L ≤ g) (x : Word L) (e : Group q E) (i : Fin 2) :
    A.portNumber u hd (step x e,i) =
      let w := A.portNumber u hd (e,i)
      ((step x w.1.1,w.1.2),w.2) := by
  simp only [portNumber,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,port_step,
    position_step u hd hl]

theorem portNumber_symm_step (A : Shape V E q d) (u : q = g+t) (hd : 2^t = d)
    (hl : L ≤ g) (x : Word L) (v : Group g V) (i j : Fin d) :
    (A.portNumber u hd).symm ((step x v,i),j) =
      let w := (A.portNumber u hd).symm ((v,i),j)
      (step x w.1,w.2) := by
  apply (A.portNumber u hd).injective
  simp only [portNumber_step u hd hl,Prod.mk.eta,Equiv.apply_symm_apply]

/-- At every step the untouched high digits index an entire column of
independent choices, with no padding between its entries. -/
abbrev Bases (L p : ℕ) (X : Type) := Word (p-L) × X

def split (h : L ≤ p) (X : Type) : Group p X ≃ Bases L p X × Word L :=
  let r := (join (show p = L + (p-L) by omega)).symm
  (Equiv.prodCongr r (Equiv.refl X)).trans <|
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodComm _ _)

theorem split_step_eq (h : L ≤ p) (x : Word L) (v : Group p X) :
    split h X (step x v) = ((split h X v).1,xor x (split h X v).2) := by
  have he : p = L + (p-L) := by omega
  simp only [split,step,translate,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,
    split_step he (le_refl L),pad_same]
  rfl

theorem split_inv (h : L ≤ p) (x : Word L) (v : Bases L p X) :
    (split h X).symm (v,x) = step x ((split h X).symm (v,0)) := by
  apply (split h X).injective
  simp only [split_step_eq,Equiv.apply_symm_apply,xor_zero]

def pairKeys (h : L ≤ g) (V : Type) (d : ℕ) :
    PairKey (Group g V) d ≃ PairKey (Bases L g V) d × Word L :=
  (Equiv.prodCongr (split h V) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _ |>.trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm))

def decision (h : L ≤ g) (V : Type) (d : ℕ) :
    Family.Decisions g d V ≃ Tape (PairKey (Bases L g V) d) L :=
  (Equiv.arrowCongr (pairKeys h V d) (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)

def extend (h : L ≤ g) (z : T ≃ Tape S L) (V : Type) (d : ℕ) :
    T × Family.Decisions g d V ≃ Tape (S ⊕ PairKey (Bases L g V) d) L :=
  (Equiv.prodCongr z (decision h V d)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm

theorem extend_left (h : L ≤ g) (z : T ≃ Tape S L) (u : T × Family.Decisions g d V)
    (s : S) (x : Word L) : extend h z V d u (.inl s) x = z u.1 s x := rfl

theorem extend_right (h : L ≤ g) (z : T ≃ Tape S L) (u : T × Family.Decisions g d V)
    (v : Group g V) (r : PairRef d) (x : Word L) :
    extend h z V d u (.inr ((split h V v).1,r)) (xor x (split h V v).2) =
      u.2 (step x v,r) := by
  have he : pairKeys h V d (step x v,r) = (((split h V v).1,r),xor x (split h V v).2) := by
    change (((split h V (step x v)).1,r),(split h V (step x v)).2) = _
    rw [split_step_eq]
  change u.2 ((pairKeys h V d).symm _) = _
  rw [← he,Equiv.symm_apply_apply]

theorem decision_local (h : L ≤ g) (z : T ≃ Tape S L)
    (ok : T × Family.Decisions g d V → Prop) (b : I → PairKey (Group g V) d) :
    Local (extend h z V d) ok 1 (fun i x u ↦ u.2 (step x (b i).1,(b i).2)) :=
  (Local.variableBit (fun i ↦ Sum.inr ((split h V (b i).1).1,(b i).2))
    (fun i ↦ (split h V (b i).1).2)).congr fun i x u _ ↦ extend_right h z u (b i).1 (b i).2 x

theorem card_eq [Fintype S] : Fintype.card (Tape S L) = 2^(Fintype.card S * 2^L) := by
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul,mul_comm]

def flat [Fintype S] (L : ℕ) : Tape S L ≃ (Fin (Fintype.card S * 2^L) → Bool) :=
  (Equiv.curry _ _ _).symm.trans <| Equiv.arrowCongr
    ((Equiv.prodCongr (Fintype.equivFin S) (Equiv.refl (Word L))).trans finProdFinEquiv)
    (Equiv.refl _)

theorem flat_apply [Fintype S] (z : Tape S L) (s : S) (i : Word L) :
    flat L z (finProdFinEquiv (Fintype.equivFin S s,i)) = z s i := by
  let e := (Equiv.prodCongr (Fintype.equivFin S) (Equiv.refl (Word L))).trans finProdFinEquiv
  change z (e.symm (e (s,i))).1 (e.symm (e (s,i))).2 = _
  rw [Equiv.symm_apply_apply]

end SuperlinearMcsp.Column
