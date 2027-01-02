/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteInit

/-!
# Rebinding the final writer state to the stream and rank passes
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

/-- Everything installed by the group sweep, before the final reset of register 8. -/
structure Placed (S : Spec D N M g k base frames W a f w c ro Inv) (t : Data a) : Prop where
  count : Countdown.Value t 0 w.shared.length
  lengths : Countdown.Value t 1 base
  pointers : Countdown.Value t 2 (ptr base w)
  buffer : Countdown.Value t 3 (buf base w)
  zero : Countdown.Value t 9 0
  sizes : ∀ q (hq : q < w.shared.length), t (wordOfNat (a-1) (base+q)) =
    wordOfNat a (packetStreamLength f.positions (w.shared[q]'hq))
  cache : ∀ q, q < N*2^g → t (wordOfNat (a-1) (field D frames (q+1) 0)) =
    wordOfNat a (RankedLeaves.cached f (Evaluator.group (Rank.item w q).short
      (w.inputs (Rank.item w q))))
  ext : ∀ q, q < N*2^g →
    t (wordOfNat (a-1) (field D frames (q+1) 1)) =
      wordOfNat a (indirectBase W N g base + q)
  indirect : ∀ q, q < N*2^g → ∃ p,
    t (wordOfNat (a-1) (indirectBase W N g base + q)) = wordOfNat a p ∧
    10 ≤ p ∧ p + Timeout.blocks k (externalBits w f q).length ≤ base ∧
    Slices.Tape t k p (externalBits w f q)
  shared : ∀ q, q < N*2^g → ∀ j : Fin (D-1),
    t (wordOfNat (a-1) (field D frames (q+1) (j.val+2))) =
      wordOfNat a (ptr base w + S.idx q j)

end SuperlinearMcsp.WordBlock.VM.Write
