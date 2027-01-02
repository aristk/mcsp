/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMChoices
import SuperlinearMcsp.VMStreamScale
import SuperlinearMcsp.JPacking

/-!
# The pair tape fits in one word per group and uses a vanishing part of the time budget
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Choices

open Expr ProgramISA WordRead LaterScale PrimeScale VerifierSize
open scoped Classical

variable {H₀ H M : ℕ}

theorem packed (h : 2 ≤ H) (hm : M ≤ P H₀ H) :
    Timeout.blocks (wordIndex H) M ≤ groups H₀ H := by
  have ha : 8 * H ≤ wordSize H := (rounded h).2.1
  have hj : J H ≤ H :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold j; omega : j H ≤ H.log2)).trans
      (Nat.log2_self_le (by omega))
  have hs : M ≤ groups H₀ H * wordSize H := hm.trans (by
    rw [← grouped H₀ H]
    exact Nat.mul_le_mul_left _ (by omega))
  change (M + (wordSize H - 1)) / wordSize H ≤ _
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < wordSize H), Nat.succ_mul]
  omega

def origin := 16

structure Scale (H₀ H : ℕ) : Prop where
  large : 4 ≤ wordSize H
  memory : origin + groups H₀ H ≤ localSize (wordSize H)
  time : 10 * groups H₀ H + 18 ≤ instructionLimit H₀ H / 8

theorem eventual (fixed : FirstScale.Fixed H₀) :
    ∃ N, ∀ H, N ≤ H → Scale H₀ H := by
  obtain ⟨N,hN⟩ := JPacking.groups_time_eventually fixed (2^18) 0
  obtain ⟨L,hL⟩ := LaterScale.eventual fixed (le_refl 8) (le_refl 1)
  refine ⟨N+L+20,?_⟩
  intro H hh
  have ha : 8 * H ≤ wordSize H := (rounded (by omega : 2 ≤ H)).2.1
  have ht := hN H (by omega)
  rw [pow_zero,mul_one] at ht
  have hq : 2^20 ≤ Q H₀ H * 2^H :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 ≤ H)).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hr := (StreamStage.room (by omega : 4 ≤ H) (hL H (by omega)).room).1
  have he : half (wordSize H) = 2 * localSize (wordSize H) := by
    unfold half localSize
    rw [show wordSize H-1 = (wordSize H-2)+1 by omega, pow_succ, mul_comm]
  rw [he] at hr
  exact ⟨by omega,by unfold origin; omega,by unfold instructionLimit; omega⟩

end SuperlinearMcsp.WordBlock.VM.Choices
