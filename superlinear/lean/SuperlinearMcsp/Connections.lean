/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Equality

/-!
# Connecting the individual demands on the four graphs

Each external bit retains its ordered pair of endpoints. Each ordinary
wire is assigned to the physical edge traversed by its path. Every uniform
lane retains its pair of labels. All these assignments are injective.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open PaddedRouting
open scoped Classical

variable {V E U L R I : Type*}

abbrev Bus (s : E → ℕ) := Σ e, Fin (s e)
abbrev leftWidth (s : Slot E U → ℕ) := fun e ↦ s (.inl (.inl e))
abbrev rightWidth (s : Slot E U → ℕ) := fun e ↦ s (.inl (.inr e))

structure Connections [Fintype V] (g h : Graph V E) (d : V × V → ℕ)
    (s : Slot E U → ℕ) (I : Type*) where
  name : I → V × V
  trip : ∀ i, Via g h (name i)
  input : Bus d ↪ I
  matchesInput : ∀ t, name (input t) = t.1
  left : Passage (fun i ↦ (trip i).left) ↪ Bus (leftWidth s)
  matchesLeft : ∀ t, (left t).1 = edgeOf (fun i ↦ (trip i).left) t
  right : Passage (fun i ↦ (trip i).right) ↪ Bus (rightWidth s)
  matchesRight : ∀ t, (right t).1 = edgeOf (fun i ↦ (trip i).right) t
  count : Bool → ℕ
  legs : ∀ b, I ↪ Fin (count b) × (V × V)
  matchesPair : ∀ b i, (legs b i).2 = endpoints (trip i) b
  fits : ∀ b e, Fintype.card V * count b ≤ s (uniformSlot b e)

variable {g h : Graph V E} [Fintype V] [Nonempty V] [Fintype L] [Fintype R]

theorem connections (U : Type*) (P : Routes g L) (Q : Routes h R)
    {d : V × V → ℕ} {q : V × V → Option (Label L R V) → ℕ} {n : ℕ}
    (hc : ∀ b, d b ≤ (∑ i, q b i) * n) :
    Nonempty (Connections g h d (fun e ↦ bits (incidence U P Q) e q * n) (Channel q n)) := by
  obtain ⟨entry, he⟩ := boundary_embedding hc
  obtain ⟨left, hl⟩ := lane_embedding _ _ (left_fits P Q q n U)
  obtain ⟨right, hr⟩ := lane_embedding _ _ (right_fits P Q q n U)
  let pair (b : Bool) (c : Channel q n) := endpoints (itinerary P Q q n c) b
  choose legs hlegs using fun b ↦ lanes_fit (pair b)
  exact ⟨⟨Sigma.fst, itinerary P Q q n, entry, he, left, hl, right, hr,
    fun b ↦ lanes (pair b), legs, hlegs, uniform_fits P Q q n⟩⟩

end SuperlinearMcsp.Flow
