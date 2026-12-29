/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeRoot

set_option linter.unusedSectionVars false

/-!
# A rank from acyclicity (sixth part of `expose`)

A rewrite of a plan may produce nodes that read nodes with larger numbers. If no node depends
on itself, the nodes can be renumbered. This file produces the injective rank that
`Plan.reorder` needs from the absence of cycles, so that a rewrite has to show only that.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `a` feeds `b`: the node `b` of `Q` reads `a`. -/
def Feeds (Q : Plan ι) (a b : ℕ) : Prop := b < Q.len ∧ (Q.node b).Uses a

/-- No node of `Q` depends on itself through one or more reading steps. -/
def Acyclic (Q : Plan ι) : Prop := ∀ j, ¬ Relation.TransGen (Feeds Q) j j

/-- The number of nodes below `j`. -/
noncomputable def depthOf (Q : Plan ι) (j : ℕ) : ℕ := by
  classical
  exact ((range Q.len).filter (fun i => Relation.TransGen (Feeds Q) i j)).card

/-- A rank that is injective on the nodes and increases along every reading step. -/
noncomputable def rankOf (Q : Plan ι) (j : ℕ) : ℕ := depthOf Q j * (Q.len + 1) + j

theorem depthOf_lt {Q : Plan ι} (hQ : Acyclic Q) {i j : ℕ} (h : Feeds Q i j) (hi : i < Q.len) :
    depthOf Q i < depthOf Q j := by
  classical
  unfold depthOf
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.tail h⟩
  · intro hsub
    have hmem : i ∈ (range Q.len).filter (fun x => Relation.TransGen (Feeds Q) x j) :=
      mem_filter.2 ⟨mem_range.2 hi, Relation.TransGen.single h⟩
    have := mem_filter.1 (hsub hmem)
    exact hQ i this.2

theorem rankOf_inj (Q : Plan ι) {i j : ℕ} (hi : i < Q.len) (hj : j < Q.len)
    (h : rankOf Q i = rankOf Q j) : i = j := by
  unfold rankOf at h
  have h1 : (depthOf Q i * (Q.len + 1) + i) % (Q.len + 1) = i := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  have h2 : (depthOf Q j * (Q.len + 1) + j) % (Q.len + 1) = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
  rw [← h1, ← h2, h]

theorem rankOf_lt {Q : Plan ι} (hQ : Acyclic Q) {i j : ℕ} (h : Feeds Q i j) (hi : i < Q.len) :
    rankOf Q i < rankOf Q j := by
  have hd := depthOf_lt hQ h hi
  have hj := h.1
  unfold rankOf
  have : depthOf Q i * (Q.len + 1) + (Q.len + 1) ≤ depthOf Q j * (Q.len + 1) := by
    calc depthOf Q i * (Q.len + 1) + (Q.len + 1) = (depthOf Q i + 1) * (Q.len + 1) := by ring
      _ ≤ depthOf Q j * (Q.len + 1) := Nat.mul_le_mul_right _ hd
  omega

/-- A plan-like structure without cycles is renumbered into a valid plan; node `j` becomes
node `pos j`. -/
theorem Plan.reorder_acyclic (Q : Plan ι) (hQ : Acyclic Q)
    (hb : ∀ j < Q.len, ∀ i, (Q.node j).Uses i → i < Q.len)
    (hout : ∀ i, Q.out.IsRef i → i < Q.len) :
    ∃ (Q' : Plan ι) (pos : ℕ → ℕ), Q'.Valid ∧ Q'.len = Q.len ∧ Q'.price = Q.price ∧
      Q'.nPriv = Q.nPriv ∧ (∀ j < Q.len, pos j < Q.len) ∧
      (∀ i < Q.len, ∀ j < Q.len, pos i = pos j → i = j) ∧
      (∀ j < Q.len, Q'.node (pos j) = (Q.node j).mapLit (Lit.mapRef pos)) ∧
      Q'.out = Q.out.mapRef pos ∧
      ∀ (E : System ι) (φ : (ι → Bool) → Bool),
        (∀ X, InCell E X → ∀ v : ℕ → Bool, (∀ j < Q.len, v j = (Q.node j).eval X v) →
          Q.out.eval v = φ X) → Q'.Computes E φ :=
  Plan.reorder_pos Q (rankOf Q) (fun _ hi _ hj h => rankOf_inj Q hi hj h)
    (fun j hj i hu => ⟨hb j hj i hu, rankOf_lt hQ ⟨hj, hu⟩ (hb j hj i hu)⟩) hout

end DenseMcsp
