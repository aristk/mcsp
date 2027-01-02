/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PanelInstall
import SuperlinearMcsp.CompareRule
import SuperlinearMcsp.PairRoles

/-!
# Explicit local instructions for a prescribed port assignment

Unlike Piece, this proposition records the instruction tag as a function
of the locally supplied port assignment. The tag can therefore be evaluated
at the ports of a concrete grouped graph without choosing a witness for that
graph.
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

abbrev ExplicitInput (A X : Type) (k d : ℕ) := A → X → Slot k d → Bits

variable [CommSemiring R] [Fintype I] [Fintype J] [DecidableEq I]

structure ExplicitPiece (r : L → Patch k d D R) (a : ExplicitInput A X k d)
    (loc : J → A) (site : I → Fin 2 → A) (w : I → ℕ) (f : X → R) where
  kernel : X → Bus w → R
  total : ∀ x, (∑ z, kernel x z) = f x
  tag : (I → Fin 2 → Fin D) → J → L
  correct : ∀ j x z u, Reads site w j z u →
    (∏ i, r (tag j i) (a (loc i) x) (u (loc i))) = kernel x z

namespace ExplicitPiece

variable {r : L → Patch k d D R} {a : ExplicitInput A X k d}
variable {loc : J → A} {site : I → Fin 2 → A} {w : I → ℕ} {f : X → R}

variable [Fintype U] [Fintype B] [DecidableEq U]

def together {loc' : B → A} {site' : U → Fin 2 → A} {w' : U → ℕ} {f' : X → R}
    (h : ExplicitPiece r a loc site w f) (h' : ExplicitPiece r a loc' site' w' f') :
    ExplicitPiece r a (Sum.elim loc loc') (Sum.elim site site') (Sum.elim w w')
      (fun x ↦ f x * f' x) where
  kernel x z := h.kernel x ((splitSum w w' z).1) * h'.kernel x ((splitSum w w' z).2)
  total x := by
    let e := splitSum w w'
    rw [Equiv.sum_comp e (fun z ↦ h.kernel x z.1 * h'.kernel x z.2),
      Fintype.sum_prod_type]
    calc
      (∑ z, ∑ z', h.kernel x z * h'.kernel x z') =
          ∑ z, h.kernel x z * ∑ z', h'.kernel x z' := by
        apply Fintype.sum_congr
        intro z
        rw [← Finset.mul_sum]
      _ = (∑ z, h.kernel x z) * (∑ z', h'.kernel x z') := by
        rw [← Finset.sum_mul]
      _ = f x * f' x := by rw [h.total, h'.total]
  tag j i :=
    match i with
    | .inl i => h.tag (fun k s ↦ j (.inl k) s) i
    | .inr i => h'.tag (fun k s ↦ j (.inr k) s) i
  correct := by
    intro j x z u hu
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·)
      (h.correct (fun k s ↦ j (.inl k) s) x ((splitSum w w' z).1) u
        (fun k s ↦ hu (.inl k) s))
      (h'.correct (fun k s ↦ j (.inr k) s) x ((splitSum w w' z).2) u
        (fun k s ↦ hu (.inr k) s))

variable [Fintype K] [DecidableEq K]

def family (loc₀ : K → J → A) (site₀ : K → I → Fin 2 → A)
    (w₀ : K → I → ℕ) (f₀ : K → X → R)
    (h : ∀ i, ExplicitPiece r a (loc₀ i) (site₀ i) (w₀ i) (f₀ i)) :
    ExplicitPiece r a (fun x : K × J ↦ loc₀ x.1 x.2)
      (fun x : K × I ↦ site₀ x.1 x.2) (fun x ↦ w₀ x.1 x.2)
      (fun x ↦ ∏ i, f₀ i x) where
  kernel x z := ∏ i, (h i).kernel x ((splitProd w₀ z) i)
  total x := by
    let e := splitProd w₀
    rw [Equiv.sum_comp e (fun z ↦ ∏ i, (h i).kernel x (z i)),
      ← Fintype.prod_sum]
    exact Fintype.prod_congr _ _ (fun i ↦ (h i).total x)
  tag j a' := (h a'.1).tag (fun i s ↦ j (a'.1,i) s) a'.2
  correct := by
    intro j x z u hu
    rw [Fintype.prod_prod_type]
    exact Fintype.prod_congr _ _ fun i ↦
      (h i).correct (fun k s ↦ j (i,k) s) x ((splitProd w₀ z) i) u
        (fun k s ↦ hu (i,k) s)

def reindex (h : ExplicitPiece r a loc site w f)
    (e : B ≃ J) {p₀ : B → A} (hl : ∀ i, p₀ i = loc (e i)) :
    ExplicitPiece r a p₀ site w f where
  kernel := h.kernel
  total := h.total
  tag j i := h.tag j (e i)
  correct := by
    intro j x z u hu
    rw [← h.correct j x z u hu, ← Equiv.prod_comp e]
    simp only [hl]

def map (h : ExplicitPiece r a loc site w f)
    {s : M → Patch k d D R} (e : L → M) (he : ∀ x, s (e x) = r x) :
    ExplicitPiece s a loc site w f where
  kernel := h.kernel
  total := h.total
  tag j i := e (h.tag j i)
  correct := by
    intro j x z u hu
    simp only [he]
    exact h.correct j x z u hu

end ExplicitPiece

/-- Comparison rules with their old local slots and future ports fixed. -/
def compareExplicit
    (a : ExplicitInput A X k d) (loc site : I → Fin 2 → A) (w : I → ℕ)
    (closed : Bool) (x : ∀ i, Fin 2 → X → PairProtocol.Bits (w i))
    (old : I → Fin 2 → Slot k d) (port : I → Fin 2 → Fin 2)
    (hold : ∀ i s y, a (loc i s) y (old i s) = List.ofFn (x i s y))
    (hc : closed → ∀ i, loc i 0 = loc i 1)
    (hs : closed = false → ∀ i s, loc i s = site i (port i s)) :
    ExplicitPiece (D := D) (optional (compareRule R)) a
      (fun z : I × Fin 2 ↦ loc z.1 z.2) site
      (fun i ↦ if closed then 0 else w i)
      (fun y ↦ ∏ i, LocalProduct.check R (x i 0 y) (x i 1 y)) where
  kernel y z := ∏ i, compareTerms R closed (x i 0 y) (x i 1 y) (z i)
  total y := by
    rw [← Fintype.prod_sum]
    exact Fintype.prod_congr _ _ (fun i ↦ compare_sum closed _ _)
  tag j ib :=
    if closed then
      if ib.2 = 0 then some (old ib.1 0, .inl (old ib.1 1)) else none
    else some (old ib.1 ib.2, .inr (j ib.1 (port ib.1 ib.2)))
  correct := by
    intro j y z u hu
    cases closed with
    | false =>
      rw [Fintype.prod_prod_type]
      apply Fintype.prod_congr
      intro i
      rw [Fin.prod_univ_two]
      have hread (s : Fin 2) :
          u (loc i s) (j i (port i s)) = List.ofFn (z i) := by
        rw [hs rfl i s, hu i (port i s)]
      simp only [Bool.false_eq_true, ite_false, optional, compareRule, Sum.elim_inr]
      rw [hold i 0, hold i 1, hread 0, hread 1]
      simp only [check_bits]
      simp [compareTerms]
    | true =>
      rw [Fintype.prod_prod_type]
      apply Fintype.prod_congr
      intro i
      rw [Fin.prod_univ_two]
      have hl : a (loc i 0) y (old i 1) = List.ofFn (x i 1 y) := by
        rw [hc (by rfl) i, hold]
      simp only [ite_true, optional, compareRule, Sum.elim_inl]
      simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [hold i 0, hl, check_bits]
      simp [compareTerms]

variable [Fintype B] [Fintype M]

/-- Panel installation with an explicitly supplied old-slot map. -/
def panelExplicit (book : K → Panel B J I R) (c : K)
    (a : ExplicitInput A X k d) (loc : M → A) (site : I → Fin 2 → A)
    (x : X → Bus (book c).old) (ρ : B → A) (e : B ↪ M)
    (he : ∀ b, loc (e b) = ρ b)
    (hs : ∀ i s, site i s = ρ ((book c).leg i s))
    (old : J → Slot k d)
    (hold : ∀ i y, a (ρ ((book c).owner i)) y (old i) = List.ofFn (x y i)) :
    ExplicitPiece (D := D) (optional (applyRecord book)) a loc site (book c).new
      (fun y ↦ (book c).value (x y)) where
  kernel y z := ∏ b, (book c).rule b (x y, z)
  total y := (book c).total (x y)
  tag j m :=
    (Function.partialInv e m).map
      (fun b ↦ (c, b, fun i ↦ some (old i), pin (book c).leg j b))
  correct := by
    intro j y z u hu
    symm
    apply Fintype.prod_of_injective e e.injective
    · intro m hm
      have h : Function.partialInv e m = none := by
        cases h' : Function.partialInv e m with
        | none => rfl
        | some b => exact False.elim (hm ⟨b, (e.injective.isPartialInv b m).mp h'⟩)
      simp only [h, Option.map_none, optional]
    · intro b
      simp only [Function.partialInv_left e.injective, he, Option.map_some, optional,
        applyRecord]
      apply (book c).localRule
      constructor
      · intro i hi
        apply Eq.symm
        apply readField_eq
        exact hi ▸ hold i y
      · intro i s h
        exact pin_read hs hu i s h

namespace PairDesk

open Energy GlobalPrice RegularNetwork.Shape.Paint

variable {v : ℕ}

/-- Local pair panel installation, with one supplied source slot per old leg. -/
def explicit (P : PairProtocol R v) (hd : 4 ≤ d) (he : 2 ∣ d)
    (a : ExplicitInput A X k d) (w : Row d → ℕ) (hw : ∀ i, w i < 2 ^ b)
    (move high : Bool) (O U V : A) (x : X → Bus (old w))
    (oldSlot : Leg d → Slot k d)
    (hold : ∀ i y, a (whereAt move O U V (owner move i)) y (oldSlot i) =
      List.ofFn (x y i)) :
    ExplicitPiece (D := D) (run (b := b) (D := D) P hd he) a
      (fun i ↦ whereAt move O U V (owner (d := d) move i))
      (channelLeg move O U V)
      (channelWidth he move high (length w 0) (length w 1) v)
      (fun y ↦ result P w high (x y)) := by
  exact panelExplicit (D := D) (book P hd he) (⟨w,hw⟩,move,high) a
    (fun i ↦ whereAt move O U V (owner (d := d) move i))
    (channelLeg move O U V) x (whereAt move O U V) (anchor hd)
    (anchor_site hd move O U V) (ports move O U V) oldSlot hold

end PairDesk

end SuperlinearMcsp.LocalChart

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

variable [CommSemiring R] [Fintype W] [Fintype E] [Fintype I] [Fintype B]
  [DecidableEq I]

/-- Install a prescribed local tag at every grouped slot and prove its contraction. -/
theorem explicitFinish (S : Shape V E p d) (w : Width p E)
    (e : Group p V ≃ Group g W × Fin k) (T : Shape W B g D)
    (O : I ≃ Word g × B) {site : I → Fin 2 → Group g W}
    (hs : ∀ i b, T.homeOf (O i) b = site i b)
    {u : I → ℕ} {f : Cut w → R}
    {r : L → Patch k d D R}
    (hp : ExplicitPiece r (fun v x ↦ localView S w e x v)
      (fun y ↦ (chart S e y).1) site u f) :
    ∀ x, LocalChart.contract S w e T (fun j ↦ u (O.symm j))
      (fun v ↦ Piece.atSlots r
        (fun s ↦ hp.tag (fun i b ↦ (T.port ((O i).2,b)).2)
          ((chart S e).symm ⟨v,s⟩))) x = f x := by
  let j (i : I) (b : Fin 2) := (T.port ((O i).2,b)).2
  intro x
  let U := fun i ↦ u (O.symm i)
  let a := (Equiv.piCongrLeft' (fun i ↦ PairProtocol.Bits (u i)) O).symm
  rw [← hp.total]
  refine Fintype.sum_equiv a _ _ ?_
  intro z
  have hr : Reads site u j (a z) (fun v ↦ T.panel U v z) := by
    intro i b
    dsimp only [j, a]
    rw [← hs, at_own_port]
    obtain ⟨i,rfl⟩ := O.symm.surjective i
    simp only [Equiv.piCongrLeft'_symm_apply_apply]
    exact congrArg (fun y ↦ List.ofFn (z y)) (O.apply_symm_apply i)
  rw [← hp.correct j x (a z) _ hr]
  let q (y : End p E) :=
    r (hp.tag j y)
      (localView S w e x (chart S e y).1) (T.panel U (chart S e y).1 z)
  change (∏ v, ∏ s, r (hp.tag j ((chart S e).symm ⟨v,s⟩))
      (localView S w e x v) (T.panel U v z)) = ∏ y, q y
  rw [← Equiv.prod_comp (chart S e).symm q, Fintype.prod_sigma]
  simp only [q, Equiv.apply_symm_apply]

end SuperlinearMcsp.LocalChart
