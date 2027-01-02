/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMColumnScale

/-!
# The group budget pays for a directory lookup on each external bit
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open WordRead LaterScale PrimeScale VerifierSize FinalLayer RegularNetwork.Family
open scoped Classical

variable {H₀ H c n : ℕ}

def columns (H₀ H : ℕ) := m H₀ H * Y H₀ H
def copied (H₀ H : ℕ) := Q H₀ H * (ScheduledRam.given H + index H₀ H)

theorem rows_exact (H₀ H : ℕ) :
    columns H₀ H * 2^upper H = groups H₀ H := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < J H from Nat.two_pow_pos _)
  rw [LaterScale.grouped,Nat.mul_assoc,J,← pow_add]
  have h : copies H = upper H + j H := row_bits H₀ H
  rw [← h]
  rfl

theorem col_count (h : 4 ≤ H) : 2^H ≤ columns H₀ H := by
  have hm : 2^H ≤ m H₀ H :=
    (Nat.le_mul_of_pos_right _ (show 0 < H by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  exact hm.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem rows_pos (h : 4 ≤ H) : 1 ≤ groups H₀ H := by
  rw [← rows_exact]
  exact ((Nat.two_pow_pos _).trans_le (col_count h)).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem copy_budget (h : 4 ≤ H) (hi : 2*index H₀ H+1 ≤ H) :
    copied H₀ H ≤ 2*groups H₀ H := by
  have hl : 2 ≤ H.log2 :=
    (Nat.le_log2 (by omega : H ≠ 0)).mpr h
  have hj : J H ≤ H :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold j;omega : j H ≤ H.log2)).trans (Nat.log2_self_le (by omega))
  have hw : W H ≤ H :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold LaterScale.low;omega : LaterScale.low H ≤ H.log2)).trans (Nat.log2_self_le (by omega))
  have hs : H*H ≤ 2^H := by
    refine le_trans (Nat.mul_le_mul Nat.lt_log2_self.le Nat.lt_log2_self.le) ?_
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold index copies at hi
    omega
  have hb : (ScheduledRam.given H + index H₀ H)*J H ≤ 2*2^H := by
    rw [Nat.add_mul]
    have hg : ScheduledRam.given H * J H ≤ 2^H :=
      (Nat.mul_le_mul_left _ hj).trans (Nat.div_mul_le_self _ _)
    have hq := (Nat.mul_le_mul (show index H₀ H ≤ H by omega) hj).trans hs
    omega
  have hm : 2^H * W H ≤ m H₀ H :=
    (Nat.mul_le_mul_left _ hw).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos _ : 0 < W H)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos _ : 0 < J H)
  calc
    copied H₀ H * W H * J H =
        Q H₀ H * ((ScheduledRam.given H + index H₀ H)*J H) * W H := by unfold copied;ac_rfl
    _ ≤ Q H₀ H * (2*2^H) * W H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
    _ = 2*(2^H*W H)*Q H₀ H := by ac_rfl
    _ ≤ 2*m H₀ H*Q H₀ H := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = 2*groups H₀ H*W H*J H := by
      rw [mul_assoc,← normalized,← LaterScale.grouped]
      ac_rfl

theorem group_time (f : FirstScale.Fixed H₀) (C : ℕ) :
    ∃ M, ∀ H, M ≤ H → C*(groups H₀ H * U H) ≤ Q H₀ H * 2^H := by
  obtain ⟨N,hN⟩ := SuperlinearMcsp.Budget.budget_time_bound_eventually
    0 0 0 C (Trigger.denominator H₀) (LaterScale.exponent f)
  obtain ⟨M,hM⟩ := ScaleTransfer.large_log N
  refine ⟨M+1,?_⟩
  intro H hh
  have hm := hN _ H (Q H₀ H) (m H₀ H) (P H₀ H) (W H) (groups H₀ H) 0 0 0
    (hM H (by omega)) (Nat.log2_self_le (by omega)) Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) (normalized H₀ H)
    le_rfl (LaterScale.grouped H₀ H).le (by simp) (Nat.zero_le _) (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < H by omega)
  rw [pow_zero,mul_one,mul_zero,add_zero,add_zero,← mul_assoc,mul_comm C H,mul_assoc] at hm
  exact hm

end SuperlinearMcsp.WordBlock.VM.Columns
