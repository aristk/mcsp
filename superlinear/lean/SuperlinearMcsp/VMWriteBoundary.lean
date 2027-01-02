/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteCombine
import SuperlinearMcsp.VMWriteLength

/-!
# The completed table of lengths initializes the frame sweep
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

theorem boundary_state (M Q : ℕ) (hl : 16 ≤ localSize a) (h9 : Countdown.Value s 9 0) :
    Expr.set (lengthBoundary s base f w Q M) 8 0 =
      Expr.set (Expr.set (lengthMemory s base f w (M*Q)) 8 0) 9 0 := by
  cases M with
  | zero =>
    simp only [lengthBoundary,ite_true,zero_mul,lengthMemory]
    symm
    apply Function.update_eq_self_iff.mpr
    apply Fin.ext
    rw [word_val (Nat.two_pow_pos a)]
    exact (Countdown.other h9 0 (by omega) (by omega : 8 < localSize a) (by decide)).symm
  | succ m =>
    have hne : wordOfNat (a-1) 9 ≠ wordOfNat (a-1) 8 := by
      intro h
      have := congrArg Fin.val h
      have hm := hl.trans (localSize_le a)
      unfold half at hm
      rw [word_val (by omega : 9 < 2^(a-1)),word_val (by omega : 8 < 2^(a-1))] at this
      contradiction
    simp only [lengthBoundary,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,lengthRowsState,
      Nat.sub_self,Nat.succ_mul,Nat.mul_comm m Q,Expr.set]
    rw [Function.update_comm hne,Function.update_idem]

theorem boundary_ready (S : Spec D N M g k base frames W a f w c ro Inv)
    (hs : Inv s) :
    let t := Expr.set (lengthBoundary (Setup.state M g base W s) base f w (2^g) M) 8 0
    Prefix S 0 t ∧ Countdown.Value t 9 0 := by
  obtain ⟨hl,hu⟩ := Setup.bounds S
  obtain ⟨h₀,h₁,h₂,h₃,h₁₁,_,h₉⟩ := Setup.registers (W := W) hl hu s
  dsimp only
  rw [boundary_state _ _ hl h₉,← S.shared]
  let init := Setup.state M g base W s
  let t := lengthMemory init base f w w.shared.length
  have hf := (layout_bounds f w c ro Inv S).2.2.2
  have hb : S.frameStart ≤ base := S.prefix_bound.trans
    ((Nat.le_add_right _ _).trans S.table_end.2.1)
  have he : 16 ≤ base := S.low.trans hb
  have hi : Inv t := lengthMemory_inv f w c ro Inv S (setup_inv hs S) hb hf _ le_rfl
  have hi' : Inv (Expr.set (Expr.set t 8 0) 9 0) := by
    apply S.inv_stable hi
    intro x hx _
    rw [set_keep _ _ (by decide : 9 < 16) hl x hx,set_keep _ _ (by decide : 8 < 16) hl x hx]
  have keep (j r : ℕ) (hj : j < 16) (hj8 : j ≠ 8) (hj9 : j ≠ 9) (hv : Countdown.Value init j r) :
      Countdown.Value (Expr.set (Expr.set t 8 0) 9 0) j r := by
    have hu := lengthMemory_reg f w init base j _ r hv he hf (by omega) hj
    exact Countdown.other (Countdown.other hu 0 (by omega) (by omega) hj8)
      0 (by omega) (by omega) hj9
  refine ⟨Prefix.start S hi' (keep _ _ (by decide) (by decide) (by decide) h₀)
    (keep _ _ (by decide) (by decide) (by decide) h₁)
    (keep _ _ (by decide) (by decide) (by decide) h₂)
    (keep _ _ (by decide) (by decide) (by decide) h₃)
    (keep _ _ (by decide) (by decide) (by decide) h₁₁) ?_,
    Countdown.self _ _ (Nat.two_pow_pos _)⟩
  intro i hi
  have hh : base+i < localSize a := by omega
  rw [Expr.set_other _ _ (by omega) hh (by omega),Expr.set_other _ _ (by omega) hh (by omega)]
  exact lengthMemory_cell f w init base hf hi le_rfl

end SuperlinearMcsp.WordBlock.VM.Write
