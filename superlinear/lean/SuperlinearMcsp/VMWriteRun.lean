/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteBoundary
import SuperlinearMcsp.VMWriteGroup
import SuperlinearMcsp.VMWriteTail

/-!
# Running both writer passes with the same expression bounds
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

theorem length_ticks (hc : ExprCostBound U c) :
    5 + (List.ofFn fun b : Fin M ↦ lengthColumnTime (2^g) c b).sum ≤ lengthLimit M g U := by
  rw [List.sum_ofFn,add_comm]
  unfold lengthLimit
  apply Nat.add_le_add_right
  have hh (b : Fin M) : lengthColumnTime (2^g) c b ≤
      15 + 5 * 2^g + 2^g * (U+29) := by
    have := Nat.mul_le_mul_left (2^g) (Nat.add_le_add_right (hc.len b) 29)
    unfold lengthColumnTime
    omega
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦ hh b)

theorem exec_of_rows (step : RowStep S U)
    (hc : ExprCostBound U c) (hstack : localSize a + U + 128 ≤ half a) (hg : 2^g < 2^a)
    (hd : f.d = D) (hs : Inv s) :
    (run D N M g k base frames W a c).Runs ro s (timeBound D N M g U (externalBitTotal N g f w))
      (fun v ↦ Rank.Plan v f k base frames w ∧ StreamStage.Before v base w f) := by
  have he := length_pass_effect f w c ro Inv S U hc hg (by omega) (setup_inv hs S)
  obtain ⟨hstart,h₉⟩ := boundary_ready S hs
  exact prepared_of_length step (by omega) hg hd hs he (length_ticks hc) hstart h₉

/-- The selected layout is prepared deterministically after the choice tape
has been drawn. The external bit count is charged once over all rows. -/
theorem run_correct (S : Spec D N M g k base frames W a f w c ro Inv)
    (hc : ExprCostBound U c) (hstack : localSize a + U + 128 ≤ half a) (hg : 2^g < 2^a)
    (he : externalBitTotal N g f w + a ≤ 2^a) (hd : f.d = D) (hs : Inv s) :
    (run D N M g k base frames W a c).Runs ro s (timeBound D N M g U (externalBitTotal N g f w))
      (fun v ↦ Rank.Plan v f k base frames w ∧ StreamStage.Before v base w f) :=
  exec_of_rows (S := S) (row_step f w c ro Inv S U hc hstack (tail_effect S hc hstack hg he))
    hc hstack hg hd hs

end SuperlinearMcsp.WordBlock.VM.Write
