/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LocalPatch

/-!
# Local instructions indexed by the old half-edges

An instruction sees the numbered slots at its assigned position. The
locations of the outgoing fields are specified later by the port layout.
The local equations hold for every completion of the other port values.
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

abbrev Input (A X : Type) (k d : ℕ) := A → X → Slot k d → Bits

def Reads (site : I → Fin 2 → A) (w : I → ℕ) (j : I → Fin 2 → Fin D)
    (z : Bus w) (u : A → Fin D → Bits) := ∀ i r, u (site i r) (j i r) = List.ofFn (z i)

variable [CommSemiring R] [Fintype I] [Fintype J] [DecidableEq I]

def Piece (r : L → Patch k d D R) (a : Input A X k d)
    (loc : J → A) (site : I → Fin 2 → A) (w : I → ℕ) (f : X → R) : Prop :=
  ∃ h : X → Bus w → R, (∀ x, (∑ z, h x z) = f x) ∧
    ∀ j : I → Fin 2 → Fin D, ∃ t : J → L, ∀ x z u, Reads site w j z u →
      (∏ i, r (t i) (a (loc i) x) (u (loc i))) = h x z

namespace Piece

variable {r : L → Patch k d D R} {a : Input A X k d}
variable {loc : J → A} {site : I → Fin 2 → A} {w : I → ℕ} {f : X → R}

theorem reindex [Fintype B] (h : Piece r a loc site w f)
    (e : B ≃ J) {p : B → A} (hl : ∀ i, p i = loc (e i)) :
    Piece r a p site w f := by
  obtain ⟨g,hg,he⟩ := h
  refine ⟨g,hg,?_⟩
  intro j
  obtain ⟨t,ht⟩ := he j
  refine ⟨t ∘ e,?_⟩
  intro x z u hu
  rw [← ht x z u hu,← Equiv.prod_comp e]
  simp only [Function.comp_def,hl]

variable [Fintype U] [Fintype B] [DecidableEq U]

theorem together {loc' : B → A} {site' : U → Fin 2 → A} {w' : U → ℕ} {f' : X → R}
    (h : Piece r a loc site w f) (h' : Piece r a loc' site' w' f') :
    Piece r a (Sum.elim loc loc') (Sum.elim site site') (Sum.elim w w') (fun x ↦ f x * f' x) := by
  obtain ⟨g,hg,he⟩ := h
  obtain ⟨g',hg',he'⟩ := h'
  let e := splitSum w w'
  refine ⟨fun x z ↦ g x (e z).1 * g' x (e z).2,?_,?_⟩
  · intro x
    dsimp only
    rw [Equiv.sum_comp e (fun y ↦ g x y.1 * g' x y.2),Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hg, hg']
  · intro j
    obtain ⟨t,ht⟩ := he (j ∘ Sum.inl)
    obtain ⟨t',ht'⟩ := he' (j ∘ Sum.inr)
    refine ⟨Sum.elim t t',?_⟩
    intro x z u hu
    rw [Fintype.prod_sum_type]
    exact congrArg₂ (· * ·)
      (ht x (e z).1 u (fun i s ↦ hu (.inl i) s))
      (ht' x (e z).2 u (fun i s ↦ hu (.inr i) s))

end Piece

end SuperlinearMcsp.LocalChart
