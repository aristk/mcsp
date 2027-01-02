/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ExplicitStepPieces
import SuperlinearMcsp.StepProgram

set_option synthInstance.maxSize 512

/-!
# A deterministic local program for a compression step

Each final slot is translated back through the grouping equivalence to its
old endpoint. The tag at that endpoint is obtained from the explicit local
piece formula and the new port numbering.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct LocalChart
open scoped Classical

variable {V E R : Type} {p d n q g t v b D : ℕ} {S : Shape V E p d}
  {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d)
  (w : Width p E)

open GraphPackets

variable [Fintype V] [Fintype E]
variable {m : ℕ} (P : PairProtocol (ZMod m) v) (hd₀ : 4 ≤ d) (he : 2 ∣ d)

abbrev explicitCodeAt :
    LocalChart.Program d b → Patch (groupFactor d) d (nextDegree d) (ZMod m) :=
  Piece.atSlots (instruction P hd₀ he)

def deterministicProgram (hw : ∀ i, w i < 2 ^ b)
    (terms : PairKey (Group g V) d → Bool) : Group g V → LocalChart.Program d b := by
  let a₀ := C.best u hd w
  let move := (C.stepData u hd w v terms).move
  let hp := C.explicit_pieces u hd a₀ w P hd₀ he hw terms move
  let O := C.stepOrder u hd w v terms
  let T := C.stepGraph u hd w v terms he
  let ports (i : StepFields V E q g d) (s : Fin 2) := (T.port ((O i).2,s)).2
  exact fun vtx slot ↦ hp.tag ports ((chart S (C.batch u hd w v terms)).symm ⟨vtx,slot⟩)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
theorem deterministicProgram_correct (hw : ∀ i, w i < 2 ^ b)
    (terms : PairKey (Group g V) d → Bool) :
    ∀ x,
      LocalChart.contract S w (C.batch u hd w v terms)
        (C.stepGraph u hd w v terms he) (C.stepWidths u hd w v terms he)
        (explicitCodeAt P hd₀ he ∘ C.deterministicProgram u hd w P hd₀ he hw terms) x =
      C.choiceValue u hd (C.best u hd w) w P terms x := by
  let a₀ := C.best u hd w
  let move := (C.stepData u hd w v terms).move
  let O := C.stepOrder u hd w v terms
  let T := C.stepGraph u hd w v terms he
  let hp := C.explicit_pieces u hd a₀ w P hd₀ he hw terms move
  have hs : ∀ i b, T.homeOf (O i) b = (frame (S.upper h) u hd move).leg i b := by
    intro i b
    exact C.step_leg u hd w v terms he i b
  intro x
  change LocalChart.contract S w (C.batch u hd w v terms) T
      (C.stepWidths u hd w v terms he)
      (fun vtx ↦ Piece.atSlots (instruction P hd₀ he)
        (fun slot ↦ hp.tag (fun i b ↦ (T.port ((O i).2,b)).2)
          ((chart S (C.batch u hd w v terms)).symm ⟨vtx,slot⟩))) x = _
  exact LocalChart.explicitFinish S w (C.batch u hd w v terms) T O hs hp x

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 600000 in
theorem deterministicProgram_eval {X : Type}
    (hw : ∀ i, w i < 2 ^ b) (F : Factor p d V (X → ZMod m)) :
    S.eval w F = ∑ terms, (C.stepGraph u hd w v terms he).eval
      (C.stepWidths u hd w v terms he)
      (applyPatch S w (C.batch u hd w v terms) (explicitCodeAt P hd₀ he)
        (C.deterministicProgram u hd w P hd₀ he hw terms) F) := by
  funext x
  rw [Shape.eval_apply, S.cut_eval, Finset.sum_apply]
  simp only [evaluate, C.deterministicProgram_correct u hd w P hd₀ he hw]
  conv_rhs => rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro y
  rw [← Finset.mul_sum, C.choice_sum]

end SuperlinearMcsp.RegularNetwork.Shape.Paint
