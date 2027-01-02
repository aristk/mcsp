/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ColorSlots
import SuperlinearMcsp.GroupIndex
import SuperlinearMcsp.GlobalDecompose

/-!
# Grouping lifted wires by the mobile endpoint

For each common translation this is a bijection on actual wires,
including the ones of width zero. A crossing carries the home group,
the position number of its color-one end, the local port number of
that end, and the rank within the resulting bundle. The rank can be
different at a different surviving copy index.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Color ColorCoordinates Energy GlobalDecompose
open scoped Classical

variable {V E : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}

abbrev Mono (q d : ℕ) (E : Type) := ((Word q × E) × Bool) × Fin (mStar d)

variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d)

def classify (A : Shape V E q d) :
    ((Word q × E) × (Bool ⊕ Fin 2)) × Fin (mStar d) ≃
      Mono q d E ⊕ Cross (Group g V) d :=
  ((Equiv.prodCongr (Equiv.prodSumDistrib _ _ _) (Equiv.refl _)).trans
    (Equiv.sumProdDistrib _ _ _)).trans (Equiv.sumCongr (Equiv.refl _)
      (Equiv.prodCongr (A.portNumber u hd) (Equiv.refl _)))

theorem classify_same (A : Shape V E q d) (x : Word q × E) (b : Bool)
    (r : Fin (mStar d)) :
    classify u hd A ((x,.inl b),r) = .inl ((x,b),r) := rfl

theorem classify_cross (A : Shape V E q d) (x : Word q × E) (k : Fin 2)
    (r : Fin (mStar d)) :
    classify u hd A ((x,.inr k),r) = .inr (A.portNumber u hd (x,k),r) := rfl

theorem classify_right (A : Shape V E q d) (x : ((Word q × E) × (Bool ⊕ Fin 2)) × Fin (mStar d)) :
    (classify u hd A x).isRight = x.1.2.isRight := by
  rcases x with ⟨⟨y,b|k⟩,r⟩ <;> rfl

def wires (a : Omega n) : Word p × E ≃ Mono q d E ⊕ Cross (Group g V) d :=
  (C.slots a).trans (classify u hd (S.upper h))

theorem cross_iff (a : Omega n) (x : Word p × E) :
    isCross d (C.wires u hd) a x = C.mixed a x := by
  have he : isCross d (C.wires u hd) a x = (C.wires u hd a x).isRight := by
    unfold isCross
    cases C.wires u hd a x <;> rfl
  rw [he,wires,Equiv.trans_apply,classify_right,slots_mixed]

theorem half_cross (x : Word p × E) :
    2 * (Finset.univ.filter (fun a ↦ isCross d (C.wires u hd) a x = true)).card =
      Fintype.card (Omega n) := by
  simp only [cross_iff]
  exact C.half_count x

theorem mono_slot (a : Omega n) (x : Word p × E) (y : Word q × E)
    (b : Bool) (r : Fin (mStar d)) (he : C.wires u hd a x = .inl ((y,b),r)) :
    (C.slots a x).1 = (y,.inl b) := by
  have h₁ := (classify u hd (S.upper h)).injective
    (show classify u hd (S.upper h) (C.slots a x) =
      classify u hd (S.upper h) ((y,.inl b),r) from he)
  exact congrArg Prod.fst h₁

theorem cross_slot (a : Omega n) (x : Word p × E) (z : Cross (Group g V) d)
    (he : C.wires u hd a x = .inr z) :
    ∃ k, (C.slots a x).1.2 = .inr k ∧
      (S.upper h).portNumber u hd (((grid h x.1).1,x.2),k) = z.1 := by
  obtain ⟨⟨y,k⟩,hy⟩ := ((S.upper h).portNumber u hd).surjective z.1
  have h₁ : C.slots a x = ((y,.inr k),z.2) := by
    apply (classify u hd (S.upper h)).injective
    rw [classify_cross,hy]
    exact he
  refine ⟨k,congrArg (fun w ↦ w.1.2) h₁,?_⟩
  rw [← C.slots_base a x,h₁]
  exact hy

variable [Fintype E]

def best (w : Width p E) := maximizingShift d (C.wires u hd) w

theorem balanced (w : Width p E) :
    (∑ e, GlobalPrice.slotPower (w e)) / 2 - (3 / 2 : ℝ) * Fintype.card (Word p × E) ≤
      crossActualScore d (C.wires u hd) w (C.best u hd w) :=
  maximizingShift_balanced _ _ _ (C.half_cross u hd)

end SuperlinearMcsp.RegularNetwork.Shape.Paint
