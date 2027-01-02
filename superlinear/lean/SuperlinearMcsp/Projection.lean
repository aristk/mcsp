/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Keeping one witness for each projected tuple

A relation on two finite types is represented by its rows. Projecting
and retaining one witness per value gives the required injectivity without
any upper bound on the number of witnesses.
-/

noncomputable section

namespace SuperlinearMcsp.Projection

open Finset
open scoped Classical

variable {A B C : Type*}

def possible [Fintype C] (f : A → B → C) (P : A → B → Prop) : Finset C :=
  univ.filter fun c ↦ ∃ a b, f a b = c ∧ P a b

theorem mem_possible [Fintype C] {f : A → B → C} {P : A → B → Prop} {c : C} :
    c ∈ possible f P ↔ ∃ a b, f a b = c ∧ P a b := by simp [possible]

variable [Fintype A] [Fintype B]

def row (edges : Finset (A × B)) (a : A) :=
  univ.filter fun b ↦ (a,b) ∈ edges

omit [Fintype A] in
theorem in_row {edges : Finset (A × B)} {a : A} {b : B} :
    b ∈ row edges a ↔ (a,b) ∈ edges := by simp [row]

theorem card_rows (edges : Finset (A × B)) :
    (∑ a, (row edges a).card) = edges.card := by
  calc
    _ = ∑ p : A × B, if p ∈ edges then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun _ _ ↦ card_filter _ _
    _ = _ := by simp

theorem representatives [Fintype C] (f : A → B → C) (P : A → B → Prop) :
    ∃ s : A → Finset B, (∑ a, (s a).card) = (possible f P).card ∧
      (∀ a b, b ∈ s a → P a b) ∧
      ∀ a b, b ∈ s a → ∀ u v, v ∈ s u → f a b = f u v → a = u ∧ b = v := by
  let T := possible f P
  have hex (c : T) : ∃ p : A × B, f p.1 p.2 = c.val ∧ P p.1 p.2 := by
    obtain ⟨a, b, he, hp⟩ := mem_possible.mp c.property
    exact ⟨(a,b), he, hp⟩
  choose p hp using hex
  have hinj : Function.Injective p := by
    intro x y he
    apply Subtype.ext
    rw [← (hp x).1, ← (hp y).1, he]
  let E := univ.image p
  have spec (a : A) (b : B) (h : b ∈ row E a) :
      ∃ c : T, p c = (a,b) ∧ f a b = c.val ∧ P a b := by
    obtain ⟨c, _, he⟩ := mem_image.mp (in_row.mp h)
    have hc := hp c
    rw [he] at hc
    exact ⟨c, he, hc⟩
  refine ⟨row E, ?_, ?_, ?_⟩
  · rw [card_rows, show E = univ.image p from rfl, card_image_of_injective _ hinj,
      card_univ, Fintype.card_coe]
  · intro a b h
    obtain ⟨_, _, _, hp⟩ := spec a b h
    exact hp
  · intro a b h u v h' he
    obtain ⟨c, hc, h₁, _⟩ := spec a b h
    obtain ⟨d, hd, h₂, _⟩ := spec u v h'
    have hcd : c = d := Subtype.ext (h₁.symm.trans (he.trans h₂))
    exact Prod.mk.inj (hc.symm.trans ((congrArg p hcd).trans hd))

end SuperlinearMcsp.Projection
