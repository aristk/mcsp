/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PanelRule

/-!
# Two local comparison instructions for an edge, including a zero-width slot
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

abbrev Compare (k d D : ℕ) := Slot k d × (Slot k d ⊕ Fin D)

variable [CommSemiring R]

def compareRule (R : Type) [CommSemiring R] (t : Compare k d D) : Patch k d D R :=
  fun old new ↦ LocalProduct.check R (old t.1) (Sum.elim old new t.2)

theorem check_bits (x y : PairProtocol.Bits n) :
    LocalProduct.check R (List.ofFn x) (List.ofFn y) = LocalProduct.check R x y := by
  by_cases h : x = y <;> simp [LocalProduct.check, List.ofFn_injective.eq_iff,h]

def compareTerms (R : Type) [CommSemiring R] (closed : Bool)
    (x y : PairProtocol.Bits n) : PairProtocol.Bits (if closed then 0 else n) → R :=
  if h : closed then fun _ ↦ LocalProduct.check R x y
  else fun z ↦ LocalProduct.check R x (cast (by simp [h]) z) *
    LocalProduct.check R y (cast (by simp [h]) z)

theorem compare_sum (closed : Bool) (x y : PairProtocol.Bits n) :
    (∑ z, compareTerms R closed x y z) = LocalProduct.check R x y := by
  cases closed
  · change (∑ z : PairProtocol.Bits n, LocalProduct.check R x z * LocalProduct.check R y z) = _
    by_cases h : x = y
    · subst y
      simp [LocalProduct.check]
    · simp [LocalProduct.check,h]
  · change (∑ _ : PairProtocol.Bits 0, LocalProduct.check R x y) = _
    simp [PairProtocol.Bits]

theorem Piece.compare [DecidableEq I] [Fintype I] (a : Input A X k d)
    (loc site : I → Fin 2 → A) (w : I → ℕ) (closed : Bool)
    (x : ∀ i, Fin 2 → X → PairProtocol.Bits (w i))
    (hr : ∀ i s, ∃ t, ∀ y, a (loc i s) y t = List.ofFn (x i s y))
    (hc : closed → ∀ i, loc i 0 = loc i 1)
    (hs : closed = false → ∀ i s, ∃ b, loc i s = site i b) :
    Piece (D := D) (optional (compareRule R)) a (fun x : I × Fin 2 ↦ loc x.1 x.2)
      site (fun i ↦ if closed then 0 else w i)
      (fun y ↦ ∏ i, LocalProduct.check R (x i 0 y) (x i 1 y)) := by
  refine Piece.each loc site _ (fun i y ↦ LocalProduct.check R (x i 0 y) (x i 1 y))
    (fun i y ↦ compareTerms R closed (x i 0 y) (x i 1 y))
    (fun i y ↦ compare_sum closed _ _) ?_
  intro i j
  choose t ht using hr i
  cases closed
  · choose s h using hs rfl i
    refine ⟨fun b ↦ some (t b,.inr (j (s b))),?_⟩
    intro y z u hu
    have read (b : Fin 2) : u (loc i b) (j (s b)) = List.ofFn z := by rw [h,hu]
    rw [Fin.prod_univ_two]
    simp only [optional,compareRule,Sum.elim_inr,ht,read,check_bits]
    rfl
  · refine ⟨fun b ↦ if b = 0 then some (t 0,.inl (t 1)) else none,?_⟩
    intro y z u hu
    have read : a (loc i 0) y (t 1) = List.ofFn (x i 1 y) := by rw [hc rfl,ht]
    rw [Fin.prod_univ_two]
    simp only [show (1 : Fin 2) ≠ 0 by decide,↓reduceIte,optional,compareRule,Sum.elim_inl,
      ht,read,check_bits,mul_one]
    rfl

end SuperlinearMcsp.LocalChart
