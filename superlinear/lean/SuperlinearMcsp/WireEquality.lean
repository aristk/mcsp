/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LocalWires

/-!
# Comparing fields at separate positions or locally
-/

noncomputable section

namespace SuperlinearMcsp.LocalProduct

open PairProtocol
open scoped Classical

variable {V X Y I R : Type} {H : View V X} {v : V} {n : ℕ}

def Known (H : View V X) (v : V) (x : X → Y) : Prop :=
  ∀ a b, H v a b → x a = x b

theorem Known.map {Z : Type} {x : X → Y} (h : Known H v x) (g : Y → Z) :
    Known H v (fun a ↦ g (x a)) := fun a b he ↦ congrArg g (h a b he)

theorem Known.tuple {D : I → Type} {f : X → ∀ i, D i}
    (h : ∀ i, Known H v (fun a ↦ f a i)) : Known H v f :=
  fun a b he ↦ funext (fun i ↦ h i a b he)

def check (R : Type) [Zero R] [One R] (x y : Y) : R := if x = y then 1 else 0

def both (l : Fin 2 → V) (n : ℕ) : View V (Bits n) :=
  fun u x y ↦ ∀ k, l k = u → x = y

variable [Fintype V] [CommSemiring R]

theorem check_contract (l : Fin 2 → V) {x y : X → Bits n}
    (hx : Known H (l 0) x) (hy : Known H (l 1) y) :
    Contract H (both l n) (fun u ↦ check R (x u) (y u)) := by
  let K := together H (both l n)
  have left : Product K (fun a ↦ check R (x a.1) a.2) := by
    apply Product.single (l 0)
    exact fun a b h ↦ congrArg₂ (check R) (hx _ _ h.1) (h.2 0 rfl)
  have right : Product K (fun a ↦ check R a.2 (y a.1)) := by
    apply Product.single (l 1)
    exact fun a b h ↦ congrArg₂ (check R) (h.2 1 rfl) (hy _ _ h.1)
  refine ⟨_,left.mul right,?_⟩
  intro u
  simp only [check,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]

theorem local_contract (l : Fin 2 → V) {x y : X → Y}
    (hx : Known H v x) (hy : Known H v y) :
    Contract H (both l 0) (fun u ↦ check R (x u) (y u)) := by
  refine ⟨fun a ↦ check R (x a.1) (y a.1),Product.single v ?_,?_⟩
  · exact fun a b h ↦ congrArg₂ (check R) (hx _ _ h.1) (hy _ _ h.1)
  · intro u
    simp [Bits]

theorem check_prod [Fintype I] {Y : I → Type} (x y : (i : I) → Y i) :
    (∏ i, check R (x i) (y i)) = check R x y := by
  by_cases he : x = y
  · subst y
    simp [check]
  · have hn : ∃ i, x i ≠ y i := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i,hi⟩ := hn
    conv_rhs => rw [check,ite_eq_right he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [check,hi])

end SuperlinearMcsp.LocalProduct
