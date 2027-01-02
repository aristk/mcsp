/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RowScore
import SuperlinearMcsp.ForwardPins

/-!
# A uniform row budget, including the private inputs

The same multiplier C bounds the cost per input bit of the code and
of the deterministic collector. All local arithmetic uses at most w
bits. There is no cost per iteration of the batch hidden in C.
-/

namespace SuperlinearMcsp.RowPins

open BatchRows Wires

variable {h w C S m k q d r a g : ℕ}

def coefficient (C : ℕ) := 8192+2048*C

theorem count_bound (hm : m = 2^h+2^h) (hr : r+1 ≤ w) :
    countCost m r ≤ 8*(2^h*w) := by
  have hh : w ≤ 2^h*w := Nat.le_mul_of_pos_left w (Nat.two_pow_pos h)
  have he : m*(2*(r+1)) ≤ 4*(2^h*w) := calc
    _ ≤ m*(2*w) := Nat.mul_le_mul_left m (by omega)
    _ = _ := by rw [hm,← two_mul]; ring
  unfold countCost
  omega

theorem local_bound (hk : k ≤ 2^h) (hr : r+2 ≤ w) (hd : d ≤ w) :
    TracePins.localCost k d r ≤ 26*(2^h*w) := by
  have hh : 1 ≤ 2^h*w := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hu : k*(4*d+4*(r+2)+1) ≤ 9*(2^h*w) := calc
    _ ≤ 2^h*(9*w) := Nat.mul_le_mul hk (by omega)
    _ = _ := by ac_rfl
  have ht := Nat.two_pow_pos h
  have hv : (k+1)*(2*r+5+1) ≤ 16*(2^h*w) := calc
    _ ≤ (2*2^h)*(8*w) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring
  unfold TracePins.localCost
  omega

theorem cost_bound (hm : m = 2^h+2^h) (hk : q+q ≤ 2^h)
    (hr : r+2 ≤ w) (hd : d ≤ w) (a : ℕ) :
    costs m q r d w a ≤ 57*(2^h*w)+6*a := by
  have hv : q*(10*w+1+1) ≤ 12*(2^h*w) := calc
    _ ≤ 2^h*(12*w) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ac_rfl
  have hv' := local_bound hk hr hd
  have hu := count_bound hm (by omega : r+1 ≤ w)
  have hh : 1 ≤ 2^h*w := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  unfold costs Mismatch.budget
  omega

theorem row_bound (hm : m = 2^h+2^h) (hk : q+q ≤ 2^h)
    (hr : r+2 ≤ w) (hd : d ≤ w) (ha : a ≤ C*(2^h*w)) (hg : g ≤ C*w) (S : ℕ) :
    5 * ChoicePorts.budget h w m (q+q) d r +
      (costs m q r d w a + queryBudget (2^h) (2^h*w) g S + 1) +
      ForwardPins.budget m q w a + (q+q)*(25*w) + 4 ≤
      coefficient C * (S+2^h*w) := by
  have he : m*w = 2^h*w+2^h*w := by rw [hm,Nat.add_mul]
  have hq : q*w ≤ 2^h*w := Nat.mul_le_mul_right _ (by omega)
  have ht : (q+q)*(25*w) ≤ 25*(2^h*w) := calc
    _ ≤ 2^h*(25*w) := Nat.mul_le_mul_right _ hk
    _ = _ := by ac_rfl
  have hu := cost_bound hm hk hr hd a
  have hv := ChoicePorts.budget_le hm hk (by omega : r ≤ w) hd (by omega)
  have hx : 2^h*g ≤ C*(2^h*w) := (Nat.mul_le_mul_left _ hg).trans (le_of_eq (by ac_rfl))
  have hh : 1 ≤ 2^h*w := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hy : coefficient C * (S+2^h*w) =
      8192*(S+2^h*w)+2048*(C*S)+2048*(C*(2^h*w)) := by unfold coefficient; ring
  rw [hy]
  unfold ForwardPins.budget queryBudget
  omega

end SuperlinearMcsp.RowPins
