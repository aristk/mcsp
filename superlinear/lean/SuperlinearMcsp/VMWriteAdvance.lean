/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteTailCode

/-!
# Advancing the external block pointer and both row counters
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

variable {len rem : ℕ}

theorem advance_value (ro : Data a) (hk : wordWidth k = a) (hl : 16 ≤ localSize a)
    (h11 : Countdown.Value s 11 p) (h14 : Countdown.Value s 14 len)
    (hlen : len + a ≤ 2^a) (hp : p + Timeout.blocks k len ≤ localSize a) :
    Gives ro s (advanceExpr a k) (p + Timeout.blocks k len) := by
  have ha : 0 < a := hk ▸ Nat.two_pow_pos k
  have hkw : k < a := hk ▸ Nat.lt_two_pow_self
  have hwide := Nat.lt_two_pow_self (n := a)
  have he := (Countdown.read ro (by omega) h14).add
    (Gives.constant ro s (by omega : a-1 < 2^a)) (by omega)
  have hb := he.shr (Gives.constant ro s (hkw.trans hwide))
  rw [Nat.shiftRight_eq_div_pow] at hb
  have hx : Gives ro s
      (bin .right (bin .plus (cell 14) (.const (a-1))) (.const k)) (Timeout.blocks k len) := by
    unfold Timeout.blocks
    rw [hk]
    rw [show 2^k = a from hk] at hb
    exact hb
  have hu := localSize_le_word a
  exact (Countdown.read ro (by omega) h11).add hx (lt_of_le_of_lt hp (by
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : a-2 < a))))

def result (s : Data a) (p i rem : ℕ) := Expr.set (Expr.set (Expr.set s 11 p) 8 i) 9 rem

theorem advance_effect (ro : Data a) (hk : wordWidth k = a) (hl : 16 ≤ localSize a)
    (hf : localSize a + 32 ≤ half a) (hi : i+1 < 2^a)
    (h8 : Countdown.Value s 8 i) (h9 : Countdown.Value s 9 (rem+1))
    (h11 : Countdown.Value s 11 p) (h14 : Countdown.Value s 14 len)
    (hlen : len + a ≤ 2^a) (hp : p + Timeout.blocks k len ≤ localSize a) :
    Effect (advanceRow k) ro s 37 (result s (p + Timeout.blocks k len) (i+1) rem) 1 := by
  have hx := advance_value ro hk hl h11 h14 hlen hp
  have he : Effect (assignCode a (.const 11) (advanceExpr a k)) ro s 17
      (Expr.set s 11 (p + Timeout.blocks k len)) 1 := by
    apply Expr.write (by omega) hx
    have hc : assignDepth (.const 11) (advanceExpr a k) ≤ 17 :=
      assignDepth_le_cost _ _
    omega
  have h8' := Countdown.other h8 (p + Timeout.blocks k len) (by omega)
    (by omega : 11 < localSize a) (by decide)
  have hx' := (Countdown.read ro (by omega) h8').add
    (Gives.constant ro _ (by omega : 1 < 2^a)) hi
  have hinc : Effect incrementRow ro (Expr.set s 11 (p + Timeout.blocks k len)) 10
      (Expr.set (Expr.set s 11 (p + Timeout.blocks k len)) 8 (i+1)) 1 := by
    apply Expr.write (by omega) hx'
    have hc : assignDepth (.const 8) (bin .plus (cell 8) (.const 1)) ≤ 10 :=
      assignDepth_le_cost _ _
    omega
  have h9' := Countdown.other (Countdown.other h9 (p + Timeout.blocks k len)
    (by omega) (by omega : 11 < localSize a) (by decide)) (i+1)
      (by omega) (by omega : 8 < localSize a) (by decide)
  exact he.prepend (hinc.prepend (Countdown.tick ro (by omega) h9' (by omega)))

theorem result_cells (hl : 16 ≤ localSize a) (hp : p < 2^a)
    (hi : i < 2^a) (hr : rem < 2^a) (s : Data a) :
    Countdown.Value (result s p i rem) 8 i ∧ Countdown.Value (result s p i rem) 9 rem ∧
    Countdown.Value (result s p i rem) 11 p := by
  unfold result
  refine ⟨?_,?_,?_⟩
  all_goals
    repeat first
      | apply Countdown.self; assumption
      | refine Countdown.other ?_ _ (by omega) (by omega) (by decide)

theorem unchanged (hl : 16 ≤ localSize a) (hj : j < localSize a)
    (hr : j < 4 ∨ 16 ≤ j) (s : Data a) (p i rem : ℕ) :
    result s p i rem (wordOfNat (a-1) j) = s (wordOfNat (a-1) j) := by
  unfold result
  rw [Expr.set_other _ _ (by omega) hj (by omega),
    Expr.set_other _ _ (by omega) hj (by omega),
    Expr.set_other _ _ (by omega) hj (by omega)]

theorem result_inv (S : Spec D N M g k base frames W a f w c ro Inv)
    (h : Inv s) (p i rem : ℕ) : Inv (result s p i rem) := by
  have hh := (Setup.bounds S).1
  apply S.inv_stable h
  intro x hx _
  unfold result
  rw [set_keep _ _ (by decide : 9 < 16) hh x hx,
    set_keep _ _ (by decide : 8 < 16) hh x hx,
    set_keep _ _ (by decide : 11 < 16) hh x hx]

end Tail

end SuperlinearMcsp.WordBlock.VM.Write
