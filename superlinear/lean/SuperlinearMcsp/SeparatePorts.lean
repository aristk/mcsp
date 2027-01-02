/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FactorJoin
import SuperlinearMcsp.Incidence
import Mathlib.Tactic.FinCases

/-!
# Distinct boundary cells

Each cell for an input or output bit in §12.1 has only one external
label. A join can turn external ports into internal ones and cannot
introduce a new external port on an internal wire.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet

open Sum
open scoped Classical

variable {X Y E F R M : Type}

def Cell.Separate (c : Cell (X ⊕ E) R) :=
  ∀ (i j : Fin c.size), (c.port i).isLeft → (c.port j).isLeft → i = j

theorem Cell.Separate.map {c : Cell (X ⊕ E) R} (h : c.Separate)
    {p : X ⊕ E → Y ⊕ F} (hp : ∀ i, (p (inr i)).isLeft = false) : (c.map p).Separate := by
  have he (i : X ⊕ E) : (p i).isLeft → i.isLeft := by
    cases i <;> simp [hp]
  exact fun i j hi hj ↦ h i j (he _ hi) (he _ hj)

theorem Cell.closed (c : Cell X R) {p : X → Y ⊕ F}
    (hp : ∀ i, (p i).isLeft = false) : (c.map p).Separate := by
  intro i j hi
  change (p (c.port i)).isLeft = true at hi
  simp [hp] at hi

variable [Fintype X] [Fintype Y]

theorem Pins.source_separate (p : Pins X Y) (k : M → X → Bool) (R : Type) [CommSemiring R]
    (i : X) : (p.source k R i).Separate := by
  unfold source
  cases p.read i with
  | none => exact fun _ _ _ _ ↦ Subsingleton.elim (α := Fin 1) _ _
  | some j =>
    change ∀ x y : Fin 2, (Fin.cases (motive := fun _ : Fin 2 ↦ Y ⊕ X) (inr i) (fun _ ↦ inl j) x).isLeft →
      (Fin.cases (motive := fun _ : Fin 2 ↦ Y ⊕ X) (inr i) (fun _ ↦ inl j) y).isLeft → x = y
    intro x y
    fin_cases x <;> fin_cases y <;> intro hx hy <;>
      first | rfl | exact False.elim (Bool.false_ne_true hx) | exact False.elim (Bool.false_ne_true hy)

namespace Net

def Separate (D : Net X R) := ∀ v, (D.cell v).Separate

theorem restricted [CommSemiring R] (D : Net X R) (p : Pins X Y) (k : M → X → Bool) :
    (D.restrict p k).Separate := by
  rintro (i | v)
  · exact (p.source_separate k R i).map (fun _ ↦ rfl)
  · exact ((D.constant M).cell v).closed (by rintro (i | e) <;> rfl)

theorem Separate.joint {D N : Net (X ⊕ X) R} (hd : D.Separate) (hn : N.Separate)
    (σ : Equiv.Perm X) : (D.joint N σ).Separate := by
  rintro (v | w)
  · exact ((hn v).map (p := last σ N.E) (fun _ ↦ rfl)).map (fun _ ↦ rfl)
  · exact (hd w).map (fun _ ↦ rfl)

variable (D : Net X R)

def outside (i : X) : D.Port := ((D.inputPort i).symm 0).val

theorem outside_label (i : X) : D.label (D.outside i) = inl i :=
  ((D.inputPort i).symm 0).property

theorem outside_unique {u : D.Port} {i : X} (h : D.label u = inl i) : D.outside i = u := by
  have he := (D.inputPort i).symm_apply_apply (⟨u,h⟩ : D.Ends (inl i))
  rw [Subsingleton.elim (D.inputPort i ⟨u,h⟩) 0] at he
  exact congrArg Subtype.val he

theorem Separate.inj {D : Net X R} (h : D.Separate) :
    Function.Injective (fun i ↦ (D.outside i).1) := by
  intro i j e
  have aux {a b : D.Port} (ha : D.label a = inl i) (hb : D.label b = inl j)
      (he : a.1 = b.1) : i = j := by
    rcases a with ⟨v,x⟩
    rcases b with ⟨w,y⟩
    change v = w at he
    subst w
    change (D.cell v).port x = inl i at ha
    change (D.cell v).port y = inl j at hb
    have := h v x y (by rw [ha]; rfl) (by rw [hb]; rfl)
    subst y
    exact Sum.inl.inj (ha.symm.trans hb)
  exact aux (D.outside_label i) (D.outside_label j) e

end Net

end SuperlinearMcsp.FactorNet
