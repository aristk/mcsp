/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Preserve

/-!
# The five supplied lists are forced exactly on routed inputs

The first three assembled pairs have prescribed left sides. The last
two have prescribed right sides. The corresponding completions use the
opposite address directions.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Splice Disagreements
open scoped Classical

variable {X K W : Type*}

structure Input (X K : Type*) where
  a : K → K
  p : K → K
  data : Pair X

abbrev Prescribed (X : Type*) := FourChoices.Quad (Cube X)
abbrev Missing (X : Type*) := Cube X × Prescribed X

def fill (d : Input X K) (z : Cube X) (w : Missing X) : Base X K :=
  ⟨d.a, d.p, d.data, (z,w.1)⟩

def aux (q : Prescribed X) (w : Missing X) : Lists X :=
  ⟨(q.1,w.2.1), (q.2.1,w.2.2.1), (w.2.2.2.1,q.2.2.1), (w.2.2.2.2,q.2.2.2)⟩

@[simp] theorem fixed_aux (q : Prescribed X) (w : Missing X) : fixed (aux q w) = q := rfl

def target (e : X ≃ K × W) (d : Input X K) :=
  (∀ j, d.a (d.p j) = j) ∧ Wordwise e d.p d.data

def expected (e : X ≃ K × W) (d : Input X K) (z : Cube X) (q : Prescribed X) : Missing X :=
  (z ∘ outer e d.p, q.1 ∘ outer e d.p, q.2.1 ∘ outer e d.p,
    q.2.2.1 ∘ outer e d.a, q.2.2.2 ∘ outer e d.a)

variable {e : X ≃ K × W} {d : Input X K} {z : Cube X} {q : Prescribed X} {w : Missing X}

theorem perfect :
    Complete e (fill d z w) (aux q w) ↔ target e d ∧ expected e d z q = w := by
  constructor
  · intro h
    have h₀ : Wordwise e d.p (z,w.1) := fun j ↦ (h.1 j).1.2.2
    have h₁ : Wordwise e d.p (q.1,w.2.1) := fun j ↦ (h.1 j).2.1
    have h₂ : Wordwise e d.p (q.2.1,w.2.2.1) := fun j ↦ (h.1 j).2.2
    have h₃ : Wordwise e d.a (q.2.2.1,w.2.2.2.1) := fun i ↦ (h.2 i).1
    have h₄ : Wordwise e d.a (q.2.2.2,w.2.2.2.2) := fun i ↦ (h.2 i).2
    exact ⟨h.routed, Prod.ext (pointwise.mp h₀) (Prod.ext (pointwise.mp h₁)
      (Prod.ext (pointwise.mp h₂) (Prod.ext (pointwise.mp h₃) (pointwise.mp h₄))))⟩
  · rintro ⟨⟨ha,hdata⟩, rfl⟩
    have hp (x : Cube X) : Wordwise e d.p (x, x ∘ outer e d.p) := pointwise.mpr rfl
    have hr (x : Cube X) : Wordwise e d.a (x, x ∘ outer e d.a) := pointwise.mpr rfl
    exact ⟨fun j ↦ ⟨⟨ha j,hdata j,hp z j⟩,hp q.1 j,hp q.2.1 j⟩,
      fun i ↦ ⟨hr q.2.2.1 i,hr q.2.2.2 i⟩⟩

variable [Fintype K]

def holdsAt (e : X ≃ K × W) (u : Base X K) (z : Lists X) (j : Bool × K) :=
  if j.1 then forward e u z j.2 else backward e u z j.2

def failures (e : X ≃ K × W) (u : Base X K) (z : Lists X) :=
  univ.filter (fun j ↦ ¬ holdsAt e u z j)

theorem failures_card (e : X ≃ K × W) (u : Base X K) (z : Lists X) :
    (failures e u z).card = errors e u z := by
  rw [failures, card_filter, Fintype.sum_prod_type, Fintype.sum_bool, errors,
    card_filter, card_filter]
  simp only [holdsAt, ite_true, Bool.false_eq_true, ite_false]

theorem failures_empty {u : Base X K} {t : Lists X} :
    failures e u t = ∅ ↔ Complete e u t := by
  rw [failures, filter_eq_empty_iff]
  constructor
  · intro h
    exact ⟨fun j ↦ Classical.byContradiction (h (x := (true,j)) (mem_univ _)),
      fun i ↦ Classical.byContradiction (h (x := (false,i)) (mem_univ _))⟩
  · rintro ⟨h₁,h₂⟩ ⟨b,i⟩ _ h
    cases b
    · exact h (h₂ i)
    · exact h (h₁ i)

theorem unique_completion :
    failures e (fill d z w) (aux q w) = ∅ ↔ target e d ∧ expected e d z q = w :=
  failures_empty.trans perfect

end SuperlinearMcsp.Records
