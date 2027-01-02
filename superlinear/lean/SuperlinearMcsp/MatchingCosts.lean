/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingFields

/-!
# Explicit parity cost for one layer of the four-list construction
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open BatchRows (rowCount slotsPerBank)

variable {h w : ℕ}

set_option exponentiation.threshold 300

def scale := 80000000

theorem row_bound (hh : 256 ≤ h) (hw : 2^267*h ≤ w) (S : ℕ) :
    4*guessCost h w + (flagCost h + 600*(2*visitCost h w + S + 1)+1) +
      fieldCost h w + 3 ≤ scale * (S + 2^h*w) := by
  have hw' : 512*h ≤ w := by omega
  have hk : slotsPerBank h ≤ 2^h := Nat.div_le_self _ _
  have hx : slotsPerBank h * w ≤ 2^h*w := Nat.mul_le_mul_right _ hk
  have hk' : 2^h ≤ 2^h*w := Nat.le_mul_of_pos_right _ (by omega)
  have he : rowCount h * w = 2^h*w+2^h*w := by rw [rowCount,Nat.add_mul]
  have hc : codeCost h w ≤ 66000 * (2^h*w) := calc
    _ ≤ 2^h * (66000*w) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl
  have hg : slotsPerBank h * (h-6+1) ≤ 2^h*w := Nat.mul_le_mul hk (by omega)
  have hs : slotsPerBank h * (1+2*(h+1)) ≤ 2^h*w := Nat.mul_le_mul hk (by omega)
  have hn := RowPins.count_bound (m := rowCount h) (h := h) rfl (by omega : h+1+1 ≤ w)
  have ht : 1 ≤ 2^h := Nat.two_pow_pos _
  have hr : rowCount h = 2^h+2^h := rfl
  unfold guessCost flagCost visitCost maskCost fieldCost scanCost scale
  dsimp only
  omega

theorem costs (D : Config h w) (P : ParityProbe (2^h*w)) :
    Costs D P.weight (scale * (P.cost + 2^h*w)) := by
  intro y
  exact assemble (compact D.hh w) (factor (D.layer y) P (all_visits D y P))
    (prepare D y) (row_bound D.hh D.hw P.cost)

end SuperlinearMcsp.MatchingBatch
