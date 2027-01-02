/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteBounds

/-!
# Uniform time and space for the table bank and layout dispatch
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr LaterScale PrimeScale VerifierSize FinalLayer
open scoped Classical

variable {m n H₀ H a card : ℕ} {ι : Type} [Fintype ι]

abbrev TableIndex (ι : Type) (n : ℕ) := ι × (Slot ⊕ TestSlot n)

theorem table_count (hn : 256 ≤ n) (hc : Fintype.card ι ≤ n) :
    Fintype.card (TableIndex ι n) ≤ n^3 := by
  simp only [TableIndex,Slot,TestSlot,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_unit]
  have h : 256*n ≤ n^2 := by simpa using promote hn 1
  rw [show (3:ℕ) = 1+2 by decide,pow_add,pow_one]
  exact Nat.mul_le_mul hc (by omega)

theorem both_passes (hn : 256 ≤ n) (hm : 1 ≤ m) (hc : card ≤ n) :
    card * (m*n^12 + 1 + m*n^12) ≤ m*n^64 := by
  have hh := scaled_pos hn hm 12
  have hg : m*n^12 + 1 + m*n^12 ≤ m*n^13 := by
    have : 256 * (m*n^12) ≤ m*n^13 := scaled_step hn m 12
    omega
  have h₁ := Nat.mul_le_mul hc hg
  rw [scaled_next] at h₁
  exact h₁.trans (scaled_restrict hn m (by decide))

theorem total_time (b : Room H₀ H) (hn : Small H₀ H n) (hc : card ≤ n) :
    card * (groups H₀ H * n^12 + 1) + groups H₀ H * n^12 ≤ instructionLimit H₀ H / 8 := by
  have hs : n * (groups H₀ H * n^12 + 1) +
      groups H₀ H * n^12 ≤ groups H₀ H * U H := by
    have ht := (both_passes hn.large (rows_pos (H₀ := H₀) b.large) le_rfl).trans
      (Nat.mul_le_mul_left _ hn.growth)
    rw [mul_add n (_ + _) _] at ht
    have := Nat.le_mul_of_pos_left (groups H₀ H * n^12) (show 0 < n by have := hn.large;omega)
    omega
  have h₁ := Nat.mul_le_mul_right (groups H₀ H * n^12 + 1) hc
  have ht := b.time
  unfold instructionLimit
  omega

theorem total_size (b : Room H₀ H) (hn : Small H₀ H n) (hc : Fintype.card ι ≤ n)
    {check emit : ι → Fragment a}
    (h₁ : ∀ i, (check i).size ≤ columns H₀ H * n^12)
    (h₂ : ∀ i, (emit i).size ≤ columns H₀ H * n^12)
    (table : TableIndex ι n → ℕ → ℕ) :
    7*(Cases.all check emit).size + (Tables.payload a (2^(H/2)) table).length ≤
      Rank.allowance H₀ H 8 := by
  have hh := col_count (H₀ := H₀) b.large
  have hm : 1 ≤ columns H₀ H := (Nat.two_pow_pos _).trans_le hh
  have hx := (Cases.all_bound h₁ h₂).trans
    ((both_passes hn.large hm hc).trans (Nat.mul_le_mul_left _ hn.growth))
  have hs := Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show H/2 ≤ H by omega)).trans hh)
    ((increase hn.large (table_count hn.large hc) (by decide : 3 ≤ 64)).trans hn.growth)
  have hk : 1 ≤ 2^(H/2) := Nat.two_pow_pos _
  rw [Tables.length]
  change _ ≤ 8*(columns H₀ H * U H + 2^(H/2))
  omega

end SuperlinearMcsp.WordBlock.VM.Columns
