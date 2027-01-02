/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

namespace SuperlinearMcsp.Growth

private theorem succ_le_pow_two (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsmall : m + 2 ≤ 2 * (m + 1) := by omega
      calc
        m + 2 ≤ 2 * (m + 1) := hsmall
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

private theorem constant_le_pow_two (c m : Nat) (hcm : c ≤ m) : c ≤ 2 ^ m := by
  calc
    c ≤ c + 1 := Nat.le_succ c
    _ ≤ 2 ^ c := succ_le_pow_two c
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hcm

/-- Every fixed polynomial is eventually bounded by `2^(n / d)`. -/
theorem polylog_absorbed (c k d : Nat) (hd : 0 < d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → c * (n + 1) ^ k ≤ 2 ^ (n / d) := by
  let T : Nat := 2 * k + 1
  let C : Nat := c * (d * T) ^ k
  refine ⟨d * (T * C), ?_⟩
  intro n hn
  let q : Nat := n / d
  let m : Nat := q / T
  have hT : 0 < T := by dsimp [T]; omega
  have hqC : T * C ≤ q := by
    apply (Nat.le_div_iff_mul_le hd).2
    calc
      (T * C) * d = d * (T * C) := by ac_rfl
      _ ≤ n := hn
  have hmC : C ≤ m := by
    apply (Nat.le_div_iff_mul_le hT).2
    calc
      C * T = T * C := by ac_rfl
      _ ≤ q := hqC
  have hqM : T * m ≤ q := by
    dsimp [m, q]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (n / d) T
  have hdivN : n < d * (q + 1) := by
    have hquot : n / d < q + 1 := by simp [q]
    have hmul := (Nat.div_lt_iff_lt_mul hd).mp hquot
    simpa [Nat.mul_comm] using hmul
  have hnq : n + 1 ≤ d * (q + 1) := by omega
  have hdivQ : q < T * (m + 1) := by
    have hquot : q / T < m + 1 := by simp [m]
    have hmul := (Nat.div_lt_iff_lt_mul hT).mp hquot
    simpa [Nat.mul_comm] using hmul
  have hqm : q + 1 ≤ T * (m + 1) := by omega
  have hnm : n + 1 ≤ (d * T) * (m + 1) := by
    calc
      n + 1 ≤ d * (q + 1) := hnq
      _ ≤ d * (T * (m + 1)) := Nat.mul_le_mul_left d hqm
      _ = (d * T) * (m + 1) := by simp [Nat.mul_assoc]
  have hpoly : c * (n + 1) ^ k ≤ C * (m + 1) ^ k := by
    calc
      c * (n + 1) ^ k ≤ c * ((d * T) * (m + 1)) ^ k :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hnm k)
      _ = C * (m + 1) ^ k := by
        simp [C, Nat.mul_pow, Nat.mul_assoc]
  have hmpoly : (m + 1) ^ k ≤ 2 ^ (m * k) := by
    calc
      (m + 1) ^ k ≤ (2 ^ m) ^ k := Nat.pow_le_pow_left (succ_le_pow_two m) k
      _ = 2 ^ (m * k) := by rw [← Nat.pow_mul]
  have hC : C ≤ 2 ^ m := constant_le_pow_two C m hmC
  have hexp : m + m * k ≤ q := by
    calc
      m + m * k = m + k * m := by rw [Nat.mul_comm m k]
      _ ≤ m + (2 * k) * m := Nat.add_le_add_left (Nat.mul_le_mul_right m (by omega)) m
      _ = T * m := by
        dsimp [T]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      _ ≤ q := hqM
  calc
    c * (n + 1) ^ k ≤ C * (m + 1) ^ k := hpoly
    _ ≤ 2 ^ m * 2 ^ (m * k) := by
      exact Nat.le_trans
        (Nat.mul_le_mul_right ((m + 1) ^ k) hC)
        (Nat.mul_le_mul_left (2 ^ m) hmpoly)
    _ = 2 ^ (m + m * k) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hexp

end SuperlinearMcsp.Growth
