/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWritePacked

/-!
# Saving the external address and loading the bit loop registers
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

namespace Tail

theorem row_number (b : Fin N) (i : Fin (2^g)) : i.val + 2^g*b.val < N*2^g := by
  have hu := Nat.mul_le_mul_left (2^g) (Nat.succ_le_of_lt b.isLt)
  rw [Nat.mul_succ,Nat.mul_comm _ N] at hu
  omega

theorem length_le (hq : q < N*2^g) :
    (externalBits w f q).length ≤ externalBitTotal N g f w := by
  unfold externalBitTotal
  apply List.single_le_sum (fun _ _ ↦ Nat.zero_le _)
  exact List.mem_ofFn.mpr ⟨⟨q,hq⟩,rfl⟩

theorem stage (S : Spec D N M g k base frames W a f w c ro Inv)
    (hc : ExprCostBound U c) (hf : localSize a + U + 128 ≤ half a)
    (b : Fin N) (i : Fin (2^g)) (rem : ℕ) (s : Data a)
    (hs : Inv s) (h8 : Countdown.Value s 8 i.val)
    (h9 : Countdown.Value s 9 (rem+1)) (h11 : Countdown.Value s 11 p) :
    let q := i.val+2^g*b.val
    let l := indirectBase W N g base + q
    ∃ t, Effect (assignCode a (indirectAddr N g base W b.val) (cell 11) ;;ᵥ
      assignCode a (.const 13) (cell 11) ;;ᵥ assignCode a (.const 14) (c.ext b)) ro s
        (U + 25) t 1 ∧ Inv t ∧ Countdown.Value t 8 i.val ∧ Countdown.Value t 9 (rem+1) ∧
      Countdown.Value t 11 p ∧ Countdown.Value t 13 p ∧
      Countdown.Value t 14 (externalBits w f q).length ∧
      t (wordOfNat (a-1) l) = wordOfNat a p ∧
      ∀ j, j < localSize a → (j < 4 ∨ 16 ≤ j) → j ≠ l →
        t (wordOfNat (a-1) j) = s (wordOfNat (a-1) j) := by
  let q := i.val+2^g*b.val
  let l := indirectBase W N g base + q
  let s₁ := Expr.set s l p
  let s₂ := Expr.set s₁ 13 p
  let len := (externalBits w f q).length
  let s₃ := Expr.set s₂ 14 len
  have hl := (Setup.bounds S).1
  have hv : S.frameStart ≤ l := S.prefix_bound.trans (Nat.le_add_right _ _)
  have hlo := S.low.trans hv
  have hi : l < localSize a := (S.line (row_number b i)).2.2
  have hp := Countdown.read ro (by omega) h11
  have haddr : Gives ro s (indirectAddr N g base W b.val) l := by
    simpa only [indirectAddr,l,q,add_assoc] using indirectExpr_gives f w c ro Inv S b i s h8
  have h₁ : Effect (assignCode a (indirectAddr N g base W b.val) (cell 11)) ro s 13 s₁ 1 := by
    apply store_update _ _ _ _ _ _ haddr hp hi
    have := assignDepth_le_cost (indirectAddr N g base W b.val) (cell 11)
    change _ ≤ 13 at this
    omega
  have hi₁ : Inv s₁ := inv_after_output_write f w c ro Inv S hs _ _ (by
    rw [word_val (hi.trans_le (localSize_le a))]
    exact hv)
  have hi₂ : Inv s₂ := S.inv_stable hi₁
    (fun j hj _ ↦ (set_keep _ _ (by decide : 13 < 16) hl j hj).symm)
  have hi₃ : Inv s₃ := S.inv_stable hi₂
    (fun j hj _ ↦ (set_keep _ _ (by decide : 14 < 16) hl j hj).symm)
  have h₁₁ : Countdown.Value s₁ 11 p := Countdown.other h11 p (by omega) hi (by omega)
  have h₂ : Effect (assignCode a (.const 13) (cell 11)) ro s₁ 8 s₂ 1 := by
    apply Expr.write (by omega) (Countdown.read ro (by omega) h₁₁)
    have hc' : assignDepth (.const 13) (cell 11) ≤ 8 := assignDepth_le_cost _ _
    omega
  have h₈ : Countdown.Value s₂ 8 i.val :=
    Countdown.other (Countdown.other h8 p (by omega) hi (by omega)) p
      (by omega) (by omega) (by decide)
  have hx := S.ext_value b i s₂ hi₂ h₈
  have h₃ : Effect (assignCode a (.const 14) (c.ext b)) ro s₂ (1+(c.ext b).cost+3) s₃ 1 := by
    apply Expr.write (by omega) hx
    have hd : assignDepth (.const 14) (c.ext b) ≤ 1 + (c.ext b).cost + 3 := assignDepth_le_cost _ _
    have := hc.ext b
    omega
  have hx' := (h₁.prepend (h₂.prepend h₃)).mono (U := U+25) (by have := hc.ext b; omega)
  refine ⟨s₃,hx',hi₃,Countdown.other h₈ _ (by omega) (by omega) (by decide),?_,?_,?_,
    Countdown.self _ _ hx.lt,?_,?_⟩
  · exact Countdown.other (Countdown.other (Countdown.other h9 p (by omega) hi (by omega))
      p (by omega) (by omega) (by decide)) len (by omega) (by omega) (by decide)
  · exact Countdown.other (Countdown.other h₁₁ p (by omega) (by omega) (by decide))
      len (by omega) (by omega) (by decide)
  · exact Countdown.other (Countdown.self _ _ hp.lt) len (by omega) (by omega) (by decide)
  · unfold s₃ s₂
    rw [Expr.set_other _ _ (by omega) hi (by omega),Expr.set_other _ _ (by omega) hi (by omega)]
    exact Function.update_self _ _ _
  · intro j hj hr hne
    unfold s₃ s₂ s₁
    rw [Expr.set_other _ _ (by omega) hj (by omega),Expr.set_other _ _ (by omega) hj (by omega),
      Expr.set_other _ _ hi hj hne]

end Tail

end SuperlinearMcsp.WordBlock.VM.Write
