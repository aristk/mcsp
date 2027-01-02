/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Reserve
import SuperlinearMcsp.VerifierSize
import SuperlinearMcsp.PrimeScale

/-!
# The later test and the RAM verifier fit the dyadic block budget

The first half pays for the repeated block's index, all non-routing
logic and all message pins. The second pays for the calls to the test.
The two halves together satisfy the hypotheses used for storage and time.
-/

namespace SuperlinearMcsp.VerifierSize

open ScheduledRam VerifierPanel PrimeScale WordRead

variable {A H a ℓ R C d k j l c : ℕ}

def count (A H : ℕ) := 2^H * H * 2^(H.log2 / (4*A)+1)
def rate (C d H : ℕ) := C*(H.log2+1)^d
def wordSize (H : ℕ) := wordWidth (wordIndex H)

theorem count_eq (A H : ℕ) :
    count A H = CompileValue.allowance A H + CompileValue.allowance A H := by
  rw [count,pow_succ,← Nat.mul_assoc,Nat.mul_two]
  rfl

theorem absorbed (h : 32768*R ≤ 2^(H.log2 / (4*A))) :
    32768 * unit H R + 780 * Reserve.budget A H ≤ count A H := by
  rw [count_eq]
  apply Nat.add_le_add
  · have hh := Nat.mul_le_mul_left (2^H*H) h
    exact (le_of_eq (show 32768*unit H R = 2^H*H*(32768*R) by
      unfold unit; ac_rfl)).trans hh
  · unfold Reserve.budget
    have := Nat.mul_div_le (CompileValue.allowance A H) 1024
    omega

theorem rate_bound (C d A : ℕ) (hA : 0 < A) :
    ∃ M, ∀ H, M ≤ H → 32768*rate C d H ≤ 2^(H.log2 / (4*A)) := by
  obtain ⟨N,hN⟩ := Growth.polylog_absorbed (32768*C) d (4*A) (by omega)
  obtain ⟨M,hM⟩ := ScaleTransfer.large_log N
  exact ⟨M,fun H hH ↦ by
    unfold rate
    rw [← Nat.mul_assoc]
    exact hN _ (hM H hH)⟩

theorem fits (hh : 4 ≤ H) (hi : 2*ℓ+1 ≤ H) (he : ℓ+1 ≤ R)
    (hk : k ≤ R*H) (hl : l ≤ R*H) (hj : j ≤ R*H) (hc : c ≤ R*H)
    (h : 32768*R ≤ 2^(H.log2 / (4*A))) :
    volumeBound ℓ H (wordSize H) k l j c (5*(wordSize H+1))
        (replay ℓ (blockSize H) (wordSize H+1)) (Reserve.budget A H) ≤ count A H :=
  (bound ⟨hh,hi,(rounded (by omega : 2 ≤ H)).2.2,he⟩ hk hl hj hc).trans (absorbed h)

end SuperlinearMcsp.VerifierSize
