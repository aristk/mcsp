/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteFinal

/-!
# Columns written before the current group
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

def cursor (N g k base W : ℕ) (f : Control.Format) (w : Wiring) (q : ℕ) :=
  externalBase W base + externalBlockPrefix N g k f w q

structure Prefix (S : Spec D N M g k base frames W a f w c ro Inv)
    (r : ℕ) (t : Data a) : Prop where
  inv : Inv t
  count : Countdown.Value t 0 w.shared.length
  lengths : Countdown.Value t 1 base
  pointers : Countdown.Value t 2 (ptr base w)
  buffer : Countdown.Value t 3 (buf base w)
  addr : Countdown.Value t 11 (cursor N g k base W f w r)
  sizes : ∀ q (hq : q < w.shared.length), t (wordOfNat (a-1) (base+q)) =
    wordOfNat a (packetStreamLength f.positions (w.shared[q]'hq))
  cache : ∀ q, q < r → t (wordOfNat (a-1) (field D frames (q+1) 0)) =
    wordOfNat a (RankedLeaves.cached f (Evaluator.group (Rank.item w q).short
      (w.inputs (Rank.item w q))))
  ext : ∀ q, q < r →
    t (wordOfNat (a-1) (field D frames (q+1) 1)) =
      wordOfNat a (indirectBase W N g base + q)
  indirect : ∀ q, q < r → t (wordOfNat (a-1) (indirectBase W N g base + q)) =
    wordOfNat a (cursor N g k base W f w q)
  tape : ∀ q, q < r → Slices.Tape t k (cursor N g k base W f w q) (externalBits w f q)
  shared : ∀ q, q < r → ∀ j : Fin (D-1),
    t (wordOfNat (a-1) (field D frames (q+1) (j.val+2))) =
      wordOfNat a (ptr base w + S.idx q j)

def rowTime (D U e : ℕ) := (D+1)*U + 11*D + 97 + (U+72)*e

/-- Only the counter values depend on where a column starts. -/
def RowStep (S : Spec D N M g k base frames W a f w c ro Inv) (U : ℕ) : Prop :=
  ∀ (b : Fin N) (i : Fin (2^g)) (rem : ℕ) (s : Data a),
    Prefix S (i.val+2^g*b.val) s → Countdown.Value s 8 i.val → Countdown.Value s 9 (rem+1) →
    ∃ t, Effect (groupBody D N g k base frames W c b) ro s
      (rowTime D U (externalBits w f (i.val+2^g*b.val)).length) t 1 ∧
      Prefix S (i.val+2^g*b.val+1) t ∧ Countdown.Value t 8 (i.val+1) ∧ Countdown.Value t 9 rem

end SuperlinearMcsp.WordBlock.VM.Write
