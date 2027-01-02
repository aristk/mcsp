/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.SimpleSlots
import SuperlinearMcsp.PairBundles

/-!
# The value of one compression step

A single shift is fixed from the old widths. The global placement may
depend on the whole array of term choices. We sum once for each array,
including distinct choices which lead to identical widths or graphs.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct
open scoped Classical

variable {V E R : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

variable [Fintype V] [Fintype E] [CommSemiring R] {v : ℕ}

theorem split_agree (x : Cut w) :
    (∏ e, agree R w x e) =
      (∏ m, agree R w x (C.monoEdge u hd a m)) *
      ((∏ z, agree R w x (C.diagEdge u hd a z)) *
      ∏ z, ∏ sr : Fin 2 × Fin (mStar d), agree R w x (C.pairEdge u hd a z sr.1 sr.2)) := by
  rw [← Equiv.prod_comp (C.byType u hd a).symm,Fintype.prod_sum_type,Fintype.prod_sum_type]
  conv_lhs => rhs; rhs; rw [Fintype.prod_prod_type]
  rfl

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 500000 in
theorem all_choices (hd₀ : 4 ≤ d) (he : 2 ∣ d) (protocol : PairProtocol R v) :
    ∃ f : (PairKey (Group g V) d → Bool) → Cut w → R,
      (∀ x, (∑ terms, f terms x) = ∏ e, agree R w x e) ∧
      ∀ terms move, Routes (C.atStep u hd a w move)
        (frame (S.upper h) u hd move).leg
        ((StepData.mk (monoWidth d (C.wires u hd a) w)
          (diagonalWidth d (C.wires u hd a) w)
          (leftWidth d (C.wires u hd a) w) (rightWidth d (C.wires u hd a) w)
          terms v).raw he move) (f terms) := by
  choose B hB hL using C.pair_local u hd a w hd₀ he protocol
  refine ⟨fun terms x ↦ (∏ m, agree R w x (C.monoEdge u hd a m)) *
      ((∏ z, agree R w x (C.diagEdge u hd a z)) * ∏ z, B z (terms z) x),?_,?_⟩
  · intro x
    rw [← Finset.mul_sum,← Finset.mul_sum,← Fintype.prod_sum (fun z k ↦ B z k x),
      C.split_agree u hd a w x]
    simp only [hB]
  · intro terms move
    have hp := Routes.family (pairSites (S := S) (h := h) u move)
      (fun z ↦ C.pairCost u hd a w he v move (terms z) z)
      (fun z ↦ B z (terms z)) (fun z ↦ hL z move (terms z))
    have h₁ := Routes.disjoint (C.diagonal_contract (R := R) u hd a w move) hp
    have h₂ := Routes.disjoint (C.mono_contract (R := R) u hd a w move) h₁
    exact h₂

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
theorem step_eval (hd₀ : 4 ≤ d) (he : 2 ∣ d) (protocol : PairProtocol R v)
    (F : Factor p d V R) :
    ∃ B : (PairKey (Group g V) d → Bool) → Factor g (nextDegree d) V R,
      S.eval w F = ∑ terms, (C.stepGraph u hd w v terms he).eval
        (C.stepWidths u hd w v terms he) (B terms) := by
  let a := C.best u hd w
  obtain ⟨f,hs,hr⟩ := C.all_choices u hd a w hd₀ he protocol
  apply S.replace_sum w F (fun terms ↦ C.stepGraph u hd w v terms he)
    (fun terms ↦ C.stepWidths u hd w v terms he)
    (fun terms ↦ C.place u hd a (C.stepData u hd w v terms).move) f hs
  intro terms
  exact relabel (C.stepGraph u hd w v terms he) (C.stepOrder u hd w v terms)
    (C.step_leg u hd w v terms he) (hr terms (C.stepData u hd w v terms).move)

end SuperlinearMcsp.RegularNetwork.Shape.Paint
