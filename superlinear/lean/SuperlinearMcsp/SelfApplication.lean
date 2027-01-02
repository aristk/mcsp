/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WeightedForest
import SuperlinearMcsp.RamScale
import SuperlinearMcsp.TableBank

/-!
# The two evaluations of the prepared input

This is a conditional interface. Its last theorem separates the two missing
constructions: compiling the lookup traversal into a uniform timed RAM program,
and constructing the compressed network for the checked computations of that
same program. It accounts for the table contents, dependence on external input,
private sums, time-zero records, unique path encoding and the extra path.
-/

namespace SuperlinearMcsp.SelfApplication

open WordRead Accounting Forest SharedTape Weighted
open Control (Format)
open Evaluator (group Fits)
open Storage (capacity image)

variable {p H k Q width : ℕ} {f : Format}

def thresholds (f : Format) (H k : ℕ) (bank : List ℕ) (w : Wiring) :=
  w.groups.flatMap fun g ↦
    let xs := w.inputs g
    trace f H k bank (encode (Control.cache f (group g.short xs))) (xs.map (Streams.stream f))
      0 f.j

def layoutCount (f : Format) (H k : ℕ) (bank : List ℕ) (w : Wiring) :=
  WeightedForest.guess k (lengths (sizes w.shared)) fun z ↦
    FieldPath.paths (wordWidth k) (thresholds f H k bank (assign w z))

/-- The bit string is passed to the decoder and to the physical bank reads. -/
def evaluate (f : Format) (H k width off : ℕ)
    (decode : Bits → Bits → Option Wiring) (input : Bits) :=
  let bank := TableBank.view H k input off
  WeightedForest.count width fun a ↦
    ((decode input a).map (layoutCount f H k bank)).getD 0

def description (K : Kernel p) (f : Format) (H k Q : ℕ) (plan tail : Bits) :=
  image Q H plan (TableBank.contents H k (Evaluator.reply (productOp K) f H) ++ tail)

structure Room (f : Format) (H k Q p : ℕ) (plan tail : Bits) : Prop where
  planFits : plan.length + (2 ^ (H / 2) * wordWidth k + tail.length) ≤ capacity Q H
  offsetsFit : Streams.replyBits f ≤ wordWidth k
  residueFits : p ≤ 2 ^ wordWidth k

variable {plan tail : Bits}

theorem sized (K : Kernel p) (room : Room f H k Q p plan tail) :
    (description K f H k Q plan tail).length = capacity Q H := by
  apply Packet.pad_length
  rw [List.length_append, List.length_append, TableBank.bank_length]
  exact room.planFits

theorem evaluation [NeZero p] (K : Kernel p) (room : Room f H k Q p plan tail)
    (hf : Fits f H) (hk : H / 4 ≤ wordWidth k)
    (decode : Bits → Bits → Option Wiring)
    (ready : ∀ a, a.length = width → ∀ w,
      decode (description K f H k Q plan tail) a = some w → Ready w f H) :
    (evaluate f H k width plan.length decode (description K f H k Q plan tail) : ZMod p) =
      WeightedForest.network K f width (decode (description K f H k Q plan tail)) := by
  have he : TableBank.view H k (description K f H k Q plan tail) plan.length = memory K f H :=
    TableBank.load_bank _ _ _ (entry_bound K f H _ room.offsetsFit room.residueFits)
  unfold evaluate
  rw [he]
  exact WeightedForest.program_cast K hf hk room.residueFits _ _ ready

variable {σ : Type}

/-- Ordinary natural counts of the RAM paths and of their fixed-size
verification certificates on the same input. -/
def ram (pgr : ChoiceTape.Code σ) (s : Execution.State σ) (H k Q : ℕ) (input : Bits) :=
  let a := wordWidth k
  ChoiceTape.runPaths (BoundedRam.clip a (a + 1) pgr) (2 ^ a) (Q * 2 ^ H / 8) s
    (Initialization.startMem input)

def checked (pgr : ChoiceTape.Code σ) (s : Execution.State σ) (H k Q : ℕ) (input : Bits) :=
  let a := wordWidth k
  let c := BoundedRam.clip a (a + 1) pgr
  let fmt := RamScale.format H Q a
  LogCheck.total c (.halt true) (2 ^ a) fmt input + LogCheck.total c s (2 ^ a) fmt input

/-- Only one input is needed for the evaluator's correctness. Its layout decoder
can read external bits even from inside the tables. -/
theorem incompatible [Fact p.Prime] (K : Kernel p) (room : Room f H k Q p plan tail)
    (hf : Fits f H) (hH : 4 ≤ H) (hQ : Q ≤ 2 ^ H) (hk : 2 * H ≤ wordWidth k)
    (decode : Bits → Bits → Option Wiring) (pgr : ChoiceTape.Code σ) (s : Execution.State σ)
    (ready : ∀ a, a.length = width → ∀ w,
      decode (description K f H k Q plan tail) a = some w → Ready w f H)
    (implements : let D := description K f H k Q plan tail
                  (ram pgr s H k Q D : ZMod p) = evaluate f H k width plan.length decode D)
    (compresses : ∀ D, D.length = capacity Q H →
      (checked pgr s H k Q D : ZMod p) = WeightedForest.network K f width (decode D)) :
    False := by
  let D := description K f H k Q plan tail
  have hd : D.length = capacity Q H := sized K room
  have hcount : checked pgr s H k Q D = 1 + ram pgr s H k Q D :=
    RamScale.counted pgr s _ hH hQ hk hd
  have hx := compresses D hd
  rw [hcount, Nat.cast_add, Nat.cast_one, ← evaluation K room hf (by omega) decode ready,
    ← implements] at hx
  have hzero : (1 : ZMod p) = 0 := add_right_cancel (hx.trans (zero_add _).symm)
  exact one_ne_zero hzero

end SuperlinearMcsp.SelfApplication
