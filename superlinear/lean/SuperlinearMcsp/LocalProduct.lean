/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Products visible at individual positions

An assignment can contain several sorts of shared and private data.
Visibility at a position is expressed by the pairs of assignments the
position cannot distinguish. Each local factor must be constant on such
pairs. Multiplying two local factors at the same position is allowed.
-/

noncomputable section

namespace SuperlinearMcsp.LocalProduct

open scoped Classical

abbrev View (V X : Type) := V → X → X → Prop

def together {V X Y : Type} (h : View V X) (k : View V Y) : View V (X × Y) :=
  fun v a b ↦ h v a.1 b.1 ∧ k v a.2 b.2

variable {V X Y R I : Type} [Fintype V] [CommSemiring R]
variable {H : View V X} {K : View V Y}

def Product (H : View V X) (f : X → R) : Prop :=
  ∃ g : V → X → R, (∀ v x y, H v x y → g v x = g v y) ∧
    ∀ x, (∏ v, g v x) = f x

namespace Product

theorem single (v : V) {f : X → R} (h : ∀ x y, H v x y → f x = f y) :
    Product H f := by
  refine ⟨fun u x ↦ if u = v then f x else 1,?_,?_⟩
  · intro u x y he
    by_cases hu : u = v
    · subst u
      simp only [ite_true, h _ _ he]
    · simp [hu]
  · intro x
    simp

theorem change {f : X → R} {g : Y → R} (hf : Product H f) (p : Y → X)
    (hp : ∀ v x y, K v x y → H v (p x) (p y)) (he : ∀ x, f (p x) = g x) :
    Product K g := by
  obtain ⟨F,hF,h⟩ := hf
  exact ⟨fun v x ↦ F v (p x), fun v x y hxy ↦ hF v _ _ (hp v x y hxy),
    fun x ↦ (h _).trans (he x)⟩

theorem pull {f : X → R} (hf : Product H f) (p : Y → X)
    (hp : ∀ v x y, K v x y → H v (p x) (p y)) :
    Product K (fun x ↦ f (p x)) := hf.change p hp (fun _ ↦ rfl)

theorem congr {f g : X → R} (hf : Product H f) (he : ∀ x, f x = g x) :
    Product H g := (funext he : f = g) ▸ hf

theorem mul {f g : X → R} (hf : Product H f) (hg : Product H g) :
    Product H (fun x ↦ f x * g x) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  refine ⟨fun v x ↦ F v x * G v x,
    fun v x y e ↦ congrArg₂ (· * ·) (hF v x y e) (hG v x y e),?_⟩
  intro x
  rw [Finset.prod_mul_distrib,h,k]

theorem all [Fintype I] {f : I → X → R} (hf : ∀ i, Product H (f i)) :
    Product H (fun x ↦ ∏ i, f i x) := by
  choose F hF h using hf
  refine ⟨fun v x ↦ ∏ i, F i v x,?_,?_⟩
  · intro v x y he
    exact Fintype.prod_congr _ _ fun i ↦ hF i v x y he
  · intro x
    rw [Finset.prod_comm]
    exact Fintype.prod_congr _ _ fun i ↦ h i x

end Product

/-- A sum of local products with one shared assignment. -/
def Contract [Fintype Y] (H : View V X) (K : View V Y) (f : X → R) : Prop :=
  ∃ g : X × Y → R, Product (together H K) g ∧ ∀ x, (∑ y, g (x,y)) = f x

namespace Contract

variable [Fintype Y] {Z : Type} [Fintype Z] {L : View V Z}

theorem reindex {f : X → R} (hf : Contract H K f) (e : Z ≃ Y)
    (hp : ∀ v x y, L v x y → K v (e x) (e y)) : Contract H L f := by
  obtain ⟨g,hg,h⟩ := hf
  refine ⟨fun p ↦ g (p.1,e p.2),hg.pull (K := together H L) (fun p ↦ (p.1,e p.2)) ?_,?_⟩
  · exact fun v x y hxy ↦ ⟨hxy.1,hp v _ _ hxy.2⟩
  · intro x
    exact (Equiv.sum_comp e (fun y ↦ g (x,y))).trans (h x)

theorem mul {f g : X → R} (hf : Contract H K f) (hg : Contract H L g) :
    Contract H (together K L) (fun x ↦ f x * g x) := by
  obtain ⟨F,hF,h⟩ := hf
  obtain ⟨G,hG,k⟩ := hg
  refine ⟨fun u ↦ F (u.1,u.2.1) * G (u.1,u.2.2),?_,?_⟩
  · exact (hF.pull (K := together H (together K L)) (fun u ↦ (u.1,u.2.1)) (fun _ _ _ a ↦ ⟨a.1,a.2.1⟩)).mul
      (hG.pull (K := together H (together K L)) (fun u ↦ (u.1,u.2.2)) (fun _ _ _ a ↦ ⟨a.1,a.2.2⟩))
  · intro x
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,k,← Finset.sum_mul,h]

theorem all [Fintype I] [DecidableEq I] {B : I → Type} [∀ i, Fintype (B i)]
    (M : ∀ i, View V (B i)) {f : I → X → R} (hf : ∀ i, Contract H (M i) (f i)) :
    Contract H (fun v (x y : ∀ i, B i) ↦ ∀ i, M i v (x i) (y i)) (fun x ↦ ∏ i, f i x) := by
  choose F hF h using hf
  refine ⟨fun u ↦ ∏ i, F i (u.1,u.2 i),?_,?_⟩
  · apply Product.all (f := fun i (u : X × (∀ i, B i)) ↦ F i (u.1,u.2 i))
    intro i
    exact (hF i).pull (K := together H (fun v (x y : ∀ i, B i) ↦ ∀ i, M i v (x i) (y i)))
      (fun u ↦ (u.1,u.2 i)) (fun _ _ _ a ↦ ⟨a.1,a.2 i⟩)
  · intro x
    rw [← Fintype.prod_sum (fun i y ↦ F i (x,y))]
    exact Fintype.prod_congr _ _ fun i ↦ h i x

end Contract

end SuperlinearMcsp.LocalProduct
