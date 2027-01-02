/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMGroupTime
import SuperlinearMcsp.VMShortRecords

/-!
# Word-size bounds for absolute addresses, comparisons and the two program passes
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open WordRead LaterScale PrimeScale VerifierSize FinalLayer RegularNetwork.Family
open scoped Classical

variable {H₀ H c n : ℕ}

structure Room (H₀ H : ℕ) : Prop where
  large : 4 ≤ H
  room : 2*index H₀ H+1 ≤ H
  time : 2^20*(groups H₀ H * U H) ≤ Q H₀ H * 2^H

theorem room_eventually (f : FirstScale.Fixed H₀) :
    ∃ M, ∀ H, M ≤ H → Room H₀ H := by
  obtain ⟨N,hN⟩ := LaterScale.eventual f (le_refl 8) (le_refl 1)
  obtain ⟨M,hM⟩ := group_time f (2^20)
  exact ⟨N+M,fun H hh ↦ ⟨(hN H (by omega)).large,(hN H (by omega)).room,hM H (by omega)⟩⟩

namespace Room

variable (b : Room H₀ H)
include b

theorem word : 8*H ≤ wordSize H := (rounded (by have := b.large;omega : 2 ≤ H)).2.1

theorem upperBound : Q H₀ H * 2^H ≤ 2^(2*H) := by
  have := b.room
  rw [Q,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem memory : Q H₀ H * 2^H < localSize (wordSize H) :=
  b.upperBound.trans_lt (Nat.pow_lt_pow_right (by decide)
    (show 2*H < wordSize H-2 by have := b.large;have := b.word;omega))

theorem stack : localSize (wordSize H) + H + 64 ≤ half (wordSize H) := by
  have := b.word
  have := b.large
  have h : 64 ≤ 2^(wordSize H - 3) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ wordSize H - 3)
  have he : H ≤ 2^(wordSize H - 3) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  unfold half localSize
  rw [show wordSize H-1=wordSize H-2+1 by omega,pow_succ,
    show wordSize H-2=wordSize H-3+1 by omega,pow_succ]
  omega

theorem input : inputSize H₀ H ≤ 2^wordSize H :=
  (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans (b.memory.le.trans (localSize_le_word _))

theorem main : groups H₀ H * U H ≤ Q H₀ H * 2^H := by
  have := b.time
  omega

theorem groups_le : groups H₀ H ≤ Q H₀ H * 2^H :=
  (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans b.main

theorem copy : copied H₀ H ≤ 2*groups H₀ H :=
  copy_budget b.large b.room

theorem length : P H₀ H ≤ 2^(3*H) := by
  have hj : J H ≤ 2^H :=
    Nat.pow_le_pow_right (by decide) (by unfold j; have := Nat.log2_le_self H;omega)
  rw [← LaterScale.grouped,show 3*H=2*H+H by omega,pow_add]
  exact Nat.mul_le_mul (b.groups_le.trans b.upperBound) hj

theorem score (hn : Small H₀ H n) : (Column.budget H₀ H).columns *
    (2^(copies H)*((Column.budget H₀ H).width ^ 2)) < half (wordSize H) := by
  have hd : D H₀ ≤ 2^H := hn.dimension.trans
    ((hn.single.trans hn.room).trans ((Nat.div_le_self _ _).trans Nat.lt_two_pow_self.le))
  have hf : (Column.budget H₀ H).width ≤ 2^H := by
    change 2^field H ≤ _
    have := b.room
    apply Nat.pow_le_pow_right (by decide)
    unfold index copies at this
    unfold field
    omega
  rw [← mul_assoc,show (Column.budget H₀ H).columns * 2^copies H = P H₀ H * D H₀
    from Column.capacity_eq H₀ H]
  apply (Nat.mul_le_mul (Nat.mul_le_mul b.length hd) (Nat.pow_le_pow_left hf 2)).trans_lt
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide)
    (show 3*H+H+H*2 < wordSize H-1 by have := b.large;have := b.word;omega)

theorem localSpace : H + 64 ≤ localSize (wordSize H) := by
  have := b.word
  have := b.large
  have h := b.stack
  unfold half at h
  rw [show wordSize H-1=wordSize H-2+1 by omega,pow_succ] at h
  unfold localSize at *
  omega

theorem safe {G : PreparedInput.Repeated H₀ H} (B : Column.Packed G c n) (hn : Small H₀ H n) :
    Safe (wordSize H) (wordIndex H) Choices.origin (upper H) (j H) (copies H) B.S := by
  have hh := b.word
  have ht := b.localSpace
  have hhi := hn.upper_le.trans (hn.single.trans hn.room)
  refine ⟨rfl,?_,by omega,B.bound.trans (b.length.trans ?_),by omega⟩
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have hj : 2^j H ≤ H :=
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        (by unfold j;omega : j H ≤ H.log2)).trans (Nat.log2_self_le (by have := b.large;omega))
    exact hj.trans ((by omega : H ≤ wordSize H))
  · exact Nat.pow_le_pow_right (by decide) (by omega)

end Room

end SuperlinearMcsp.WordBlock.VM.Columns
