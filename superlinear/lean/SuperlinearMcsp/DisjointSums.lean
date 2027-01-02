/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LocalProduct

/-!
# Summing away a disjoint family of private variables

No cardinality assumptions are needed on the fibers. Each assignment
to the original variables corresponds to precisely one assignment to
the families at the positions, including any empty families.
-/

noncomputable section

namespace SuperlinearMcsp.LocalProduct

open scoped Classical

variable {V X R I : Type} {B : I → Type} (o : I → V)

def atOwner (o : I → V) (B : I → Type) : View V (∀ i, B i) :=
  fun v x y ↦ ∀ i, o i = v → x i = y i

abbrev Part (o : I → V) (B : I → Type) (v : V) := (i : {i // o i = v}) → B i.val

def separate (B : I → Type) : (∀ i, B i) ≃ ∀ v, Part o B v where
  toFun x _ i := x i.val
  invFun y i := y (o i) ⟨i,rfl⟩
  left_inv _ := rfl
  right_inv y := by
    funext v i
    obtain ⟨i,rfl⟩ := i
    rfl

variable [∀ i, Inhabited (B i)]

def supply (v : V) (x : Part o B v) (i : I) : B i :=
  if h : o i = v then x ⟨i,h⟩ else default

theorem supply_local (v : V) (x : ∀ i, B i) :
    atOwner o B v x (supply o v (separate o B x v)) := by
  intro i hi
  simp only [supply,dite_eq_left hi]
  rfl

variable [Fintype V] [Fintype I] [DecidableEq I] [∀ i, Fintype (B i)] [CommSemiring R]

theorem Product.sum_private {H : View V X} {g : X × (∀ i, B i) → R}
    (hg : Product (together H (atOwner o B)) g) (hr : ∀ v x, H v x x) :
    Product H (fun x ↦ ∑ z, g (x,z)) := by
  obtain ⟨f,hf,he⟩ := hg
  refine ⟨fun v x ↦ ∑ z : Part o B v, f v (x,supply o v z),?_,?_⟩
  · intro v x y h
    exact Fintype.sum_congr _ _ fun z ↦ hf v _ _ ⟨h,fun _ _ ↦ rfl⟩
  · intro x
    rw [Fintype.prod_sum (fun v z ↦ f v (x,supply o v z))]
    symm
    apply Fintype.sum_equiv (separate o B)
    intro z
    rw [← he]
    exact Fintype.prod_congr _ _ fun v ↦ hf v _ _ ⟨hr v x,supply_local o v z⟩

end SuperlinearMcsp.LocalProduct
