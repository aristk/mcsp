/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphPrice
import SuperlinearMcsp.StepWidths
import SuperlinearMcsp.SlotCensus

/-!
# The graph and actual energy after one grouping step

The new base edge set is independent of the retained copy index,
all old widths, and all pair choices. There are just two choices of
incidence and shifts, indexed by the one placement bit. Widths are
assigned after changing the reference index to the first wire end.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates
open scoped Classical

variable {V E : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable [Fintype V] [Fintype E]

variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d)
variable (w : Width p E) (v : ℕ) (terms : PairKey (Group g V) d → Bool)

def stepData : StepData (Mono q d E) (Group g V) d :=
  let W := C.wires u hd
  let a := C.best u hd w
  ⟨monoData d W w a, diagonalData d W w a, leftData d W w a, rightData d W w a, terms, v⟩

def next (A : Shape V E q d) (he : 2 ∣ d) (move : Bool) :
    Shape V (StepBase V E d) g (nextDegree d) :=
  (frame A u hd move).shape (all_slots A u hd he move)

def stepGraph (he : 2 ∣ d) : Shape V (StepBase V E d) g (nextDegree d) :=
  next u hd (S.upper h) he (C.stepData u hd w v terms).move

def stepOrder : StepFields V E q g d ≃ Word g × StepBase V E d :=
  (frame (S.upper h) u hd (C.stepData u hd w v terms).move).reorder

def stepWidths (he : 2 ∣ d) : Width g (StepBase V E d) :=
  fun y ↦ (C.stepData u hd w v terms).width he ((C.stepOrder u hd w v terms).symm y)

theorem step_leg (he : 2 ∣ d) (z : StepFields V E q g d) (k : Fin 2) :
    (C.stepGraph u hd w v terms he).homeOf (C.stepOrder u hd w v terms z) k =
      (frame (S.upper h) u hd (C.stepData u hd w v terms).move).leg z k :=
  Frame.shape_leg _ _ _ _

theorem step_width (he : 2 ∣ d) (z : StepFields V E q g d) :
    C.stepWidths u hd w v terms he (C.stepOrder u hd w v terms z) =
    (C.stepData u hd w v terms).width he z := by
  rw [stepWidths,Equiv.symm_apply_apply]

theorem step_power (he : 2 ∣ d) :
    (∑ e, slotPower (C.stepWidths u hd w v terms he e)) = C.chosen u hd w v terms := by
  rw [← Equiv.sum_comp (C.stepOrder u hd w v terms)]
  simp only [step_width,StepData.total]
  rfl

omit [Fintype E] in
include C u hd in
theorem same_factor :
    factor (Fintype.card (Group g V)) (nextDegree d) =
      factor (Fintype.card (Group p V)) d := by
  rw [factor,factor,← Nat.cast_mul,← Nat.cast_mul,C.ports_conserved u hd]

theorem graph_shrink (hd₀ : 4 ≤ d) (he : 2 ∣ d) (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    let P := Fintype.card (Group p V)
    factor (Fintype.card (Group g V)) (nextDegree d) *
      (∑ e, slotPower (C.stepWidths u hd w v terms he e)) ≤
      Price.rho * (factor P d * ∑ e, slotPower (w e)) +
        ((d:ℝ)^Price.beta * perWire d) * (P:ℝ)^Price.beta := by
  rw [C.same_factor u hd,C.step_power]
  exact C.shrink u hd w v terms hd₀ he hv hv'

end SuperlinearMcsp.RegularNetwork.Shape.Paint
