/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.StepPieces
import SuperlinearMcsp.PatchEval

/-!
# Applying bounded programs at every position of the next graph
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct LocalChart
open scoped Classical

variable {V E R : Type} {p d n q g t v b D : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

open GraphPackets

variable [Fintype V] [Fintype E]
variable {m : ℕ} (P : PairProtocol (ZMod m) v) (hd₀ : 4 ≤ d) (he : 2 ∣ d)

abbrev codeAt (P : PairProtocol (ZMod m) v) (hd₀ : 4 ≤ d) (he : 2 ∣ d) :
    LocalChart.Program d b → Patch (groupFactor d) d (nextDegree d) (ZMod m) :=
  Piece.atSlots (instruction P hd₀ he)

def batch (v : ℕ) (terms : PairKey (Group g V) d → Bool) :=
  C.grouping u hd (C.best u hd w) (C.stepData u hd w v terms).move

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
theorem program (hw : ∀ i, w i < 2 ^ b) (terms : PairKey (Group g V) d → Bool) :
    ∃ r : Group g V → LocalChart.Program d b, ∀ x,
      LocalChart.contract S w (C.batch u hd w v terms) (C.stepGraph u hd w v terms he)
        (C.stepWidths u hd w v terms he) (codeAt P hd₀ he ∘ r) x =
        C.choiceValue u hd (C.best u hd w) w P terms x := by
  let a := C.best u hd w
  exact Piece.finish S w (C.batch u hd w v terms) (C.stepGraph u hd w v terms he)
    (C.stepOrder u hd w v terms) (C.step_leg u hd w v terms he)
    (C.pieces u hd a w P hd₀ he hw terms (C.stepData u hd w v terms).move)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
theorem program_eval {X : Type} (hw : ∀ i, w i < 2 ^ b) (F : Factor p d V (X → ZMod m)) :
    ∃ r : (PairKey (Group g V) d → Bool) → Group g V → LocalChart.Program d b,
      S.eval w F = ∑ terms, (C.stepGraph u hd w v terms he).eval
        (C.stepWidths u hd w v terms he)
        (applyPatch S w (C.batch u hd w v terms) (codeAt P hd₀ he) (r terms) F) := by
  choose r hr using C.program u hd w P hd₀ he hw
  refine ⟨r,?_⟩
  funext x
  rw [Shape.eval_apply,S.cut_eval,Finset.sum_apply]
  simp only [evaluate,hr]
  conv_rhs => rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro y
  rw [← Finset.mul_sum,C.choice_sum]

end SuperlinearMcsp.RegularNetwork.Shape.Paint
