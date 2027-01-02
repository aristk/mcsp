/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BoundaryScale

namespace SuperlinearMcsp.Shallow

/-- Bound the large payload after choosing the logarithmic split. -/
theorem dyadic_payload_bound (n L r v t B : ℕ)
    (hL : 3 ≤ L) (hr : r ≤ 5 * L + 2) (hv : v = n - 12 * L)
    (h12L : 12 * L ≤ n) (htle : t ≤ r)
    (hB : B ≤ 2 ^ (r - t + 1))
    (hNupper : n ≤ 2 ^ (L + 1)) :
    B * 2 ^ v * 2 ^ (t + 6) * n ^ 2 ≤ 2 ^ n := by
  have hBpow : B * 2 ^ v * 2 ^ (t + 6) ≤ 2 ^ (r + v + 7) := by
    calc
      B * 2 ^ v * 2 ^ (t + 6) ≤
          2 ^ (r - t + 1) * 2 ^ v * 2 ^ (t + 6) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB)
      _ = 2 ^ (r + v + 7) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        omega
  have hnSq : n ^ 2 ≤ 2 ^ (2 * (L + 1)) := by
    calc
      n ^ 2 ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left hNupper 2
      _ = 2 ^ (2 * (L + 1)) := by rw [← Nat.pow_mul]; congr 1; omega
  have hexp : r + v + 7 + 2 * (L + 1) ≤ n := by
    have hloggap : r + 9 ≤ 10 * L := by omega
    rw [hv]
    omega
  calc
    B * 2 ^ v * 2 ^ (t + 6) * n ^ 2 ≤
        2 ^ (r + v + 7) * 2 ^ (2 * (L + 1)) := Nat.mul_le_mul hBpow hnSq
    _ = 2 ^ (r + v + 7 + 2 * (L + 1)) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hexp

/-- Bound the linear payload using a cubic exponential tail estimate. -/
theorem linear_payload_bound (n t : ℕ)
    (hpowt : 2 ^ t ≤ 2 * n)
    (hpoly : 64 * (n + 1) ^ 3 ≤ 2 ^ n) :
    2 ^ (t + 4) * n ^ 2 ≤ 2 ^ n := by
  have hsmall : 2 ^ (t + 4) ≤ 64 * n := by
    calc
      2 ^ (t + 4) = 2 ^ t * 2 ^ 4 := by rw [Nat.pow_add]
      _ ≤ 2 * n * 16 := Nat.mul_le_mul_right 16 hpowt
      _ ≤ 64 * n := by omega
  have hpoly3 : 64 * n ^ 3 ≤ 2 ^ n := by
    calc
      64 * n ^ 3 ≤ 64 * (n + 1) ^ 3 := Nat.mul_le_mul_left 64
        (Nat.pow_le_pow_left (by omega) 3)
      _ ≤ 2 ^ n := hpoly
  calc
    2 ^ (t + 4) * n ^ 2 ≤ (64 * n) * n ^ 2 := Nat.mul_le_mul_right _ hsmall
    _ = 64 * n ^ 3 := by ring
    _ ≤ 2 ^ n := hpoly3

end SuperlinearMcsp.Shallow
