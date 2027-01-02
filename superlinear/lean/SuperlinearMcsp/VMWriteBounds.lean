/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDecisionSize
import SuperlinearMcsp.VMWrite

/-!
# Total size and running time of the two scans of the wiring
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr
open scoped Classical

variable {m n d V E g Z q : ℕ}

theorem scaled_restrict (hn : 256 ≤ n) (m : ℕ) {i j : ℕ} (h : i ≤ j) :
    m*n^i ≤ m*n^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)

theorem write_size (hn : 256 ≤ n) (hm : 1 ≤ m) (hd : d ≤ n)
    (hv : V ≤ m) (he : E ≤ m*n) :
    Write.sizeBound d V E (n^4) ≤ m*n^7 := by
  calc
    _ ≤ 45*m + m*n*(n^4+44) + m*((n+2)*n^4 + 11*n + 179) := by
      unfold Write.sizeBound
      gcongr
      omega
    _ = 2*(m*n^5) + 2*(m*n^4) + 55*(m*n) + 224*m := by ring
    _ ≤ _ := by
      have h₀ := scaled_restrict hn m (show 4 ≤ 5 by decide)
      have h₁ := scaled_restrict hn m (show 1 ≤ 5 by decide)
      have h₂ := scaled_restrict hn m (show 0 ≤ 5 by decide)
      have h₃ := scaled_step hn m 5
      have h₄ := scaled_step hn m 6
      simp only [pow_zero,mul_one,pow_one,Nat.reduceAdd] at h₁ h₂ h₃ h₄
      omega

theorem write_by_size (d V E g q Z : ℕ) :
    Write.timeBound d V E g q Z ≤
      2 * Write.sizeBound d V E q * 2^g + (q+72)*Z := by
  have hh : 1 ≤ 2^g := Nat.two_pow_pos _
  calc
    _ ≤ 45*2^g + E * (15*2^g + 5*2^g + 2^g*(q+29)) +
        V * (15*2^g + 5*2^g + 2^g*((d+1)*q + 11*d + 97)) + (q+72)*Z := by
      unfold Write.timeBound
      dsimp only
      gcongr <;> omega
    _ ≤ _ := by
      unfold Write.sizeBound
      ring_nf
      omega

theorem write_time (hn : 256 ≤ n) (hm : 1 ≤ m) (hd : d ≤ n)
    (hv : V ≤ m) (he : E ≤ m*n) (hz : Z ≤ 2*(m*2^g)) :
    Write.timeBound d V E g (n^4) Z ≤ m*2^g*n^8 := by
  refine (write_by_size ..).trans ?_
  calc
    _ ≤ 2*(m*n^7)*2^g + (n^4+72)*(2*(m*2^g)) := by
      gcongr
      exact write_size hn hm hd hv he
    _ = 2*(m*2^g*n^7) + 2*(m*2^g*n^4) + 144*(m*2^g) := by ring
    _ ≤ _ := by
      have h₁ := scaled_restrict hn (m*2^g) (show 4 ≤ 7 by decide)
      have h₂ := scaled_restrict hn (m*2^g) (show 0 ≤ 7 by decide)
      have h₃ := scaled_step hn (m*2^g) 7
      simp only [pow_zero,mul_one,Nat.reduceAdd] at h₂ h₃
      omega

end SuperlinearMcsp.WordBlock.VM.Columns
