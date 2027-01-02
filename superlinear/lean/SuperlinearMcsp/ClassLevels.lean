/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowShape

/-!
# Depth of the balanced tree over groups
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

theorem levels {n h r w F g J t : ℕ} (hn : 1 ≤ n) (hr : h+r = n)
    (ht : g*2^t ≤ 2*n) (hw : n ≤ w) (hc : w ≤ J*2^t)
    (hroom : 2^h*w+F ≤ 2^n) (hwide : J*2^h*n ≤ 2*(2^h*w+F)*g) :
    ∃ s : ℕ, 1 ≤ s ∧ J ≤ 2^s ∧ 2^s ≤ 2*J ∧ n.log2 ≤ t+s ∧ t+s ≤ r+3 := by
  let s := J.log2+1
  have hj : J ≤ 2^s := Nat.lt_log2_self.le
  have hJ : J ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at hc
    omega
  have hs : 2^s ≤ 2*J := by
    have := Nat.log2_self_le hJ
    dsimp [s]
    rw [pow_succ]
    omega
  have hmin : n ≤ 2^(t+s) := by
    rw [pow_add,mul_comm]
    exact (hw.trans hc).trans (Nat.mul_le_mul_right _ hj)
  refine ⟨s,Nat.succ_pos _,hj,hs,(Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
    ((Nat.log2_self_le (by omega : n ≠ 0)).trans hmin),?_⟩
  apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos h)
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ = 2^s*(2^h*n)*2^t := by rw [pow_add]; ring
    _ ≤ 2*(J*2^h*n)*2^t := by
      have he := Nat.mul_le_mul_right (2^t) (Nat.mul_le_mul_right (2^h*n) hs)
      exact he.trans_eq (by ring)
    _ ≤ 2*(2*(2^h*w+F)*g)*2^t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwide)
    _ = 4*(2^h*w+F)*(g*2^t) := by ring
    _ ≤ 4*2^n*(2*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hroom) ht
    _ = _ := by rw [← hr,pow_add,pow_add]; ring

end SuperlinearMcsp.RowClass
