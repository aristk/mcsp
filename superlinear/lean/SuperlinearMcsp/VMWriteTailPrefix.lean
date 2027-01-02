/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteIndirect

/-!
# Extending the written prefix after the frame stores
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

theorem Prefix.finish_row (tail : TailStep S U)
    (b : Fin N) (i : Fin (2^g)) (rem : ℕ) {s u : Data a}
    (h : Prefix S (i.val+2^g*b.val) s) (hu : Inv u)
    (h8 : Countdown.Value u 8 i.val) (h9 : Countdown.Value u 9 (rem+1))
    (h11 : Countdown.Value u 11 (cursor N g k base W f w (i.val+2^g*b.val)))
    (hold : ∀ j, j < localSize a → Old D N g k base frames W f w (i.val+2^g*b.val) j →
      u (wordOfNat (a-1) j) = s (wordOfNat (a-1) j))
    (hcache : u (wordOfNat (a-1) (field D frames (i.val+2^g*b.val+1) 0)) =
      wordOfNat a (RankedLeaves.cached f (Evaluator.group (Rank.item w (i.val+2^g*b.val)).short
        (w.inputs (Rank.item w (i.val+2^g*b.val))))))
    (hext : u (wordOfNat (a-1) (field D frames (i.val+2^g*b.val+1) 1)) =
      wordOfNat a (indirectBase W N g base + (i.val+2^g*b.val)))
    (hshared : ∀ j : Fin (D-1),
      u (wordOfNat (a-1) (field D frames (i.val+2^g*b.val+1) (j.val+2))) =
        wordOfNat a (ptr base w + S.idx (i.val+2^g*b.val) j)) :
    ∃ t, Effect (rowTail N g k base W c b) ro u
        (U + 80 + (U+72)*(externalBits w f (i.val+2^g*b.val)).length) t 1 ∧
      Prefix S (i.val+2^g*b.val+1) t ∧ Countdown.Value t 8 (i.val+1) ∧ Countdown.Value t 9 rem := by
  let q := i.val+2^g*b.val
  have hq : q < N*2^g := Tail.row_number b i
  obtain ⟨t,he,ht,h₈,h₉,h₁₁,ha,htape,hkeep⟩ := tail b i rem u hu h8 h9 h11
  have hl := S.table_end.1
  have hx := S.frame_bound b i 0 (Nat.zero_le _)
  have hwrite (j : ℕ) (hj : j ≤ D) :
      u (wordOfNat (a-1) (field D frames (q+1) j)) =
        t (wordOfNat (a-1) (field D frames (q+1) j)) := by
    apply hkeep _ (S.address hq hj).2.2
    have hp : 16 ≤ field D frames (q+1) j := by
      have := S.low
      have := S.frameStart_le_frames
      unfold Rank.field
      omega
    exact .inr (.inl ⟨hp,(S.frame_bound b i j hj).trans_le (Nat.le_add_right _ q)⟩)
  refine ⟨t,he,h.extend hq ?_ ht h₁₁ ?_ ?_ ha htape ?_,h₈,h₉⟩
  · intro j hj hj'
    rw [← hold j hj hj']
    apply hkeep _ hj
    unfold Old at hj'
    omega
  · rw [← hwrite 0 (Nat.zero_le _)]
    exact hcache
  · rw [← hwrite 1 S.dim_pos]
    exact hext
  · intro j
    rw [← hwrite _ (by omega : j.val+2 ≤ D)]
    exact hshared j

end SuperlinearMcsp.WordBlock.VM.Write
