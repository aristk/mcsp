/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteFinal

/-!
# Physical addresses and value bounds for each row in the output table
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} (S : Spec D N M g k base frames W a f w c ro Inv)

theorem split_row (hq : q < N*2^g) :
    ∃ b : Fin N, ∃ i : Fin (2^g), i.val + 2^g*b.val = q :=
  ⟨⟨q / 2^g,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hq⟩,
    ⟨q % 2^g,Nat.mod_lt _ (Nat.two_pow_pos _)⟩, Nat.mod_add_div q (2^g)⟩

namespace Spec

include S

theorem table_end :
    16 ≤ indirectBase W N g base ∧
    indirectBase W N g base + N*2^g ≤ base ∧
    base ≤ ptr base w ∧ ptr base w ≤ localSize a ∧ localSize a < 2^a := by
  obtain ⟨hl,hh,he,hu⟩ := layout_bounds f w c ro Inv S
  unfold groupCount at hh
  have ha : 1 ≤ a := by
    by_contra! h
    rw [show a = 0 by omega] at hu
    unfold localSize at hu
    norm_num at hu
    omega
  exact ⟨hl,by omega,Nat.le_add_right _ _,hu,
    Nat.pow_lt_pow_right (by decide) (by omega : a - 2 < a)⟩

theorem address (hq : q < N*2^g) (hj : j ≤ D) :
    10 ≤ field D frames (q+1) j ∧ field D frames (q+1) j < ptr base w ∧
      field D frames (q+1) j < localSize a := by
  obtain ⟨b,i,rfl⟩ := split_row hq
  have hr := S.frame_bound b i j hj
  obtain ⟨_,hb,hp,hs,_⟩ := S.table_end
  have hs' := S.low
  have hl := S.frameStart_le_frames
  refine ⟨?_,by omega,by omega⟩
  unfold Rank.field
  omega

theorem line (hq : q < N*2^g) :
    10 ≤ indirectBase W N g base + q ∧ indirectBase W N g base + q < ptr base w ∧
      indirectBase W N g base + q < localSize a := by
  obtain ⟨hl,hb,hp,hs,_⟩ := S.table_end
  omega

theorem cache_fits (h : Inv s) (hq : q < N*2^g) :
    RankedLeaves.cached f (Evaluator.group (Rank.item w q).short
      (w.inputs (Rank.item w q))) < 2^a := by
  obtain ⟨b,i,rfl⟩ := split_row hq
  obtain ⟨hl,hb,hp,hs,hh⟩ := S.table_end
  have hi : i.val < 2^a := (Nat.le_add_right _ _).trans_lt (hq.trans_le (by omega))
  have hi' : Inv (Expr.set s 8 i.val) := S.inv_stable h
    (fun x hx _ ↦ (set_keep _ _ (by decide : 8 < 16) (by omega) x hx).symm)
  exact (S.cache b i _ hi' (Countdown.self _ _ hi)).lt

theorem shared_fits (hj : j < w.shared.length) :
    ptr base w+j < 2^a := by
  have ht := S.stop_bound
  unfold StreamStage.stop StreamStage.buf at ht
  exact (show ptr base w+j < localSize a by omega).trans_le (localSize_le_word a)

end Spec

namespace Finish

variable {bs : Bits}
variable (ht : AgreeBelow (localSize a) (Expr.set s 8 n) t)
include ht

theorem same (hl : 16 ≤ localSize a) (hi : i < localSize a) (hne : i ≠ 8) :
    t (wordOfNat (a-1) i) = s (wordOfNat (a-1) i) := by
  rw [← ht _ (by rw [word_val (hi.trans_le (localSize_le a))];exact hi)]
  exact Expr.set_other _ _ (by omega) hi hne

theorem reg (hl : 16 ≤ localSize a) (hi : i < 16) (hne : i ≠ 8)
    (hv : Countdown.Value s i m) :
    t (wordOfNat (a-1) i) = wordOfNat a m := by
  rw [same ht hl (hi.trans_le hl) hne,← show _ = m from hv,word_equal]

theorem tape (hl : 16 ≤ localSize a) (hp : 10 ≤ p) (h : Slices.Tape s k p bs) :
    Slices.Tape t k p bs := by
  refine ⟨h.fits,?_⟩
  intro i hi
  rw [same ht hl (by have := h.fits;omega : p+i < localSize a) (by omega)]
  exact h.data _ hi

theorem saved (hl : 16 ≤ localSize a) (hi : 10 ≤ i ∧ i < ptr base w ∧ i < localSize a)
    (hv : s (wordOfNat (a-1) i) = wordOfNat a m) (hm : m < 2^a) :
    Rank.Preserved t (ptr base w) i m :=
  ⟨hi.2.1,hi.1,hi.2.2,hm,(same ht hl hi.2.2 (by omega)).trans hv⟩

end Finish

end SuperlinearMcsp.WordBlock.VM.Write
