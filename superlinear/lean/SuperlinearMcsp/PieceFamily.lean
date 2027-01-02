/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PatchPiece

/-!
# Repeating a list of independent local instructions
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

namespace Piece

variable {r : L → Patch k d D R} {a : Input A X k d}
variable [CommSemiring R] [Fintype I] [Fintype J] [DecidableEq I]

theorem family [Fintype K] [DecidableEq K]
    (loc : K → J → A) (site : K → I → Fin 2 → A) (w : K → I → ℕ) (f : K → X → R)
    (h : ∀ i, Piece r a (loc i) (site i) (w i) (f i)) :
    Piece r a (fun x : K × J ↦ loc x.1 x.2)
      (fun x : K × I ↦ site x.1 x.2) (fun x ↦ w x.1 x.2) (fun x ↦ ∏ i, f i x) := by
  choose g hg he using h
  let e := splitProd w
  refine ⟨fun x z ↦ ∏ i, g i x (e z i),?_,?_⟩
  · intro x
    dsimp only
    rw [Equiv.sum_comp e (fun y ↦ ∏ i, g i x (y i)), ← Fintype.prod_sum]
    exact Fintype.prod_congr _ _ fun i ↦ hg i x
  · intro j
    choose t ht using fun i ↦ he i (fun s ↦ j (i,s))
    refine ⟨fun a ↦ t a.1 a.2,?_⟩
    intro x z u hu
    rw [Fintype.prod_prod_type]
    exact Fintype.prod_congr _ _ fun i ↦ ht i x (e z i) u (fun s b ↦ hu (i,s) b)

theorem each (loc : I → J → A) (site : I → Fin 2 → A) (w : I → ℕ)
    (f : I → X → R) (g : ∀ i, X → PairProtocol.Bits (w i) → R)
    (hs : ∀ i x, (∑ z, g i x z) = f i x)
    (hl : ∀ i (j : Fin 2 → Fin D), ∃ t : J → L, ∀ x z (u : A → Fin D → Bits),
      (∀ s, u (site i s) (j s) = List.ofFn z) →
      (∏ k, r (t k) (a (loc i k) x) (u (loc i k))) = g i x z) :
    Piece r a (fun x : I × J ↦ loc x.1 x.2) site w (fun x ↦ ∏ i, f i x) := by
  refine ⟨fun x z ↦ ∏ i, g i x (z i),?_,?_⟩
  · intro x
    dsimp only
    rw [← Fintype.prod_sum]
    exact Fintype.prod_congr _ _ (fun i ↦ hs i x)
  · intro j
    choose t ht using fun i ↦ hl i (j i)
    refine ⟨fun a ↦ t a.1 a.2,?_⟩
    intro x z u hu
    rw [Fintype.prod_prod_type]
    exact Fintype.prod_congr _ _ (fun i ↦ ht i x (z i) u (hu i))

end Piece

end SuperlinearMcsp.LocalChart
