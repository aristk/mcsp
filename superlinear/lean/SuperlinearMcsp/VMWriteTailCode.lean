/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteExtend

/-!
# Writing the external part of one row
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} {S : Spec D N M g k base frames W a f w c ro Inv}

def indirectAddr (N g base W col : ℕ) :=
  bin .plus (.const (indirectBase W N g base + 2^g*col)) (cell 8)

def advanceExpr (a k : ℕ) :=
  bin .plus (cell 11) (bin .right (bin .plus (cell 14) (.const (a-1))) (.const k))

def advanceRow (k : ℕ) : Fragment a :=
  Expr.assignCode a (.const 11) (advanceExpr a k) ;;ᵥ incrementRow ;;ᵥ decrementRows

def rowTail (N g k base W : ℕ) (c : CodeRows D N M) (b : Fin N) : Fragment a :=
  Expr.assignCode a (indirectAddr N g base W b.val) (cell 11) ;;ᵥ
    Expr.assignCode a (.const 13) (cell 11) ;;ᵥ
    Expr.assignCode a (.const 14) (c.ext b) ;;ᵥ
    External.pack k 13 14 (c.bit b) ;;ᵥ advanceRow k

def TailStep (_S : Spec D N M g k base frames W a f w c ro Inv) (U : ℕ) : Prop :=
  ∀ (b : Fin N) (i : Fin (2^g)) (rem : ℕ) (s : Data a), Inv s →
    Countdown.Value s 8 i.val → Countdown.Value s 9 (rem+1) →
    Countdown.Value s 11 (cursor N g k base W f w (i.val+2^g*b.val)) →
    let q := i.val+2^g*b.val
    ∃ t, Effect (rowTail N g k base W c b) ro s (U + 80 + (U+72)*(externalBits w f q).length) t 1 ∧
      Inv t ∧ Countdown.Value t 8 (i.val+1) ∧ Countdown.Value t 9 rem ∧
      Countdown.Value t 11 (cursor N g k base W f w (q+1)) ∧
      t (wordOfNat (a-1) (indirectBase W N g base + q)) = wordOfNat a (cursor N g k base W f w q) ∧
      Slices.Tape t k (cursor N g k base W f w q) (externalBits w f q) ∧
      ∀ j, j < localSize a →
        (j < 4 ∨ 16 ≤ j ∧ j < indirectBase W N g base + q ∨
          externalBase W base ≤ j ∧ j < cursor N g k base W f w q ∨ base ≤ j) →
        s (wordOfNat (a-1) j) = t (wordOfNat (a-1) j)

end SuperlinearMcsp.WordBlock.VM.Write
