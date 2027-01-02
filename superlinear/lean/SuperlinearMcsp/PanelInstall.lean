/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PanelRule

/-!
# Placing one instruction per abstract role, including coincident roles
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

variable [Fintype B] [Fintype I] [DecidableEq I] [CommSemiring R]

def pin (leg : I → Fin 2 → B) (j : I → Fin 2 → Fin D) (b : B) (i : I) :=
  if h : ∃ s, leg i s = b then some (j i h.choose) else none

omit [Fintype B] [Fintype I] [DecidableEq I] in
theorem pin_read {leg : I → Fin 2 → B} {w : I → ℕ} {j : I → Fin 2 → Fin D}
    {ρ : B → A} {site : I → Fin 2 → A} (hs : ∀ i s, site i s = ρ (leg i s))
    {z : Bus w} {u : A → Fin D → Bits} (hu : Reads site w j z u)
    {b : B} (i : I) (s : Fin 2) (he : leg i s = b) :
    z i = readField (u (ρ b)) (pin leg j b i) (w i) := by
  have hh : ∃ s, leg i s = b := ⟨s,he⟩
  rw [pin,dite_eq_left hh]
  apply Eq.symm
  apply readField_eq
  exact (show site i hh.choose = ρ b from (hs _ _).trans (congrArg ρ hh.choose_spec)) ▸
    hu i hh.choose

theorem Piece.panel [Fintype M] (book : K → Panel B J I R) (c : K)
    (a : Input A X k d) (loc : M → A) (site : I → Fin 2 → A)
    (x : X → Bus (book c).old)
    (ρ : B → A) (e : B ↪ M) (he : ∀ b, loc (e b) = ρ b)
    (hs : ∀ i s, site i s = ρ ((book c).leg i s))
    (hr : ∀ i, ∃ t, ∀ y, a (ρ ((book c).owner i)) y t = List.ofFn (x y i)) :
    Piece (D := D) (optional (applyRecord book)) a loc site (book c).new
      (fun y ↦ (book c).value (x y)) := by
  choose t ht using hr
  refine ⟨fun y z ↦ ∏ b, (book c).rule b (x y,z),fun y ↦ (book c).total (x y),?_⟩
  intro j
  let recd (b : B) : Record K B J I k d D :=
    (c,b,fun i ↦ some (t i),pin (book c).leg j b)
  refine ⟨fun m ↦ (Function.partialInv e m).map recd,?_⟩
  intro y z u hu
  symm
  apply Fintype.prod_of_injective e e.injective
  · intro m hm
    have h : Function.partialInv e m = none := by
      cases h : Function.partialInv e m with
      | none => rfl
      | some b => exact False.elim (hm ⟨b,(e.injective.isPartialInv b m).mp h⟩)
    simp only [h,Option.map_none,optional]
  · intro b
    simp only [Function.partialInv_left e.injective,he,Option.map_some,optional,applyRecord,recd]
    apply (book c).localRule
    constructor
    · intro i hi
      apply Eq.symm
      apply readField_eq
      exact hi ▸ ht i y
    · exact fun i s h ↦ pin_read hs hu i s h

namespace Piece

variable {r : L → Patch k d D R} {a : Input A X k d}

omit [Fintype B] in
theorem map [Fintype M] {loc : M → A} {site : I → Fin 2 → A}
    {w : I → ℕ} {f : X → R} (h : Piece r a loc site w f)
    {s : U → Patch k d D R} (e : L → U) (he : ∀ x, s (e x) = r x) :
    Piece s a loc site w f := by
  obtain ⟨g,hg,ht⟩ := h
  refine ⟨g,hg,?_⟩
  intro j
  obtain ⟨t,ht⟩ := ht j
  refine ⟨fun i ↦ e (t i),?_⟩
  intro x z u hu
  simp only [he]
  exact ht x z u hu

end Piece

end SuperlinearMcsp.LocalChart
