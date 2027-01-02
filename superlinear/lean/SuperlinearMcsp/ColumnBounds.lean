/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SuperlinearMcsp.ColumnCost

/-!
# Arithmetic bound for the column layout

The number of column groups is chosen by division, while the bank output
selector has a coefficient asymptotic to `1/n`. This file isolates the
integer arithmetic needed by the circuit construction.
-/

namespace SuperlinearMcsp.ColumnBounds

private theorem pow_two_ge_32_mul (k : Nat) (hk : 8 ≤ k) :
    32 * k ≤ 2 ^ k := by
  refine Nat.le_induction (m := 8) ?_ ?_ k hk
  · norm_num
  · intro j hj ih
    calc
      32 * (j + 1) ≤ 2 * (32 * j) := by omega
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

private theorem log2_le_div32 {n : Nat} (hn : 256 ≤ n) :
    Nat.log2 n ≤ n / 32 := by
  have hn0 : n ≠ 0 := by omega
  have hk8 : 8 ≤ Nat.log2 n := by
    apply (Nat.le_log2 hn0).2
    norm_num at hn ⊢
    omega
  have hp : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
  have hm := pow_two_ge_32_mul (Nat.log2 n) hk8
  omega

set_option maxHeartbeats 1000000 in
private theorem pow7_le_two_pow {n : Nat} (hn : 256 ≤ n) : n ^ 7 ≤ 2 ^ n := by
  let t := Nat.log2 n + 1
  have hlog := log2_le_div32 hn
  have ht : t ≤ n / 32 + 1 := by dsimp [t]; omega
  have ht7 : 7 * t ≤ n := by omega
  have hnt : n ≤ 2 ^ t := by
    dsimp [t]
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  calc
    n ^ 7 ≤ (2 ^ t) ^ 7 := Nat.pow_le_pow_left hnt 7
    _ = 2 ^ (t * 7) := by rw [← Nat.pow_mul]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega)

set_option maxHeartbeats 1000000 in
/-- Main column-bank arithmetic estimate. -/
theorem column_bounds :
    ∃ K N : Nat, ∀ n h r w F : Nat, N ≤ n → h + r = n →
      r ≤ 5 * n.log2 → n ≤ w →
      2 ^ h * w + F + 2 ^ h * w ≤ 2 ^ n →
      ∃ a b g l : Nat, a + b = h ∧ 2 ^ b ≤ (g + 1) * l ∧
        (SuperlinearMcsp.ColumnCost.total a b g l r w F * n) * n ≤
          (2 ^ h * w + F + 2 ^ h * n) * n + K * n.log2 * 2 ^ n := by
  refine ⟨200, 256, ?_⟩
  intro n h r w F hn hEq hr hw hBudget
  let t := n.log2 + 1
  let b := 2 * t
  let a := h - b
  let l := h - 5 * t
  let g := 2 ^ b / l
  have hlog := log2_le_div32 hn
  have hn0 : n ≠ 0 := by omega
  have hkPow : 2 ^ n.log2 ≤ n := Nat.log2_self_le hn0
  have hlog8 : 8 ≤ n.log2 := by
    apply (Nat.le_log2 hn0).2
    norm_num at hn ⊢
    omega
  have hlog32 : 32 * n.log2 ≤ n := by
    calc
      32 * n.log2 ≤ 2 ^ n.log2 := pow_two_ge_32_mul _ hlog8
      _ ≤ n := hkPow
  have htBound : t ≤ n / 32 + 1 := by dsimp [t]; omega
  have hrSmall : r ≤ 5 * n.log2 := hr
  have hB : b ≤ h := by dsimp [b, t]; omega
  have hlHalf : n / 2 ≤ l := by dsimp [l, t]; omega
  have hlPos : 0 < l := by omega
  have hlLeH : l ≤ h := by dsimp [l]; omega
  have hhLeN : h ≤ n := by omega
  have hNle2l : n ≤ 2 * l := by omega
  have hNleLplus : n ≤ l + 10 * t := by dsimp [l, t]; omega
  have haB : a + b = h := by dsimp [a]; omega
  have haPos : 0 ≤ a := by dsimp [a]; omega
  have hPowT : n ≤ 2 ^ t := by
    dsimp [t]
    rw [Nat.log2_eq_log_two]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hPowTUpper : 2 ^ t ≤ 2 * n := by
    dsimp [t]
    calc
      2 ^ (n.log2 + 1) = 2 ^ n.log2 * 2 := by simp [Nat.pow_succ]
      _ ≤ 2 * n := by nlinarith [hkPow]
  have hPowBLower : n ^ 2 ≤ 2 ^ b := by
    dsimp [b]
    calc
      n ^ 2 = n * n := by simp [pow_two]
      _ ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul hPowT hPowT
      _ = 2 ^ (2 * t) := by rw [← Nat.pow_add]; congr 1; omega
  have hPowBUpper : 2 ^ b ≤ 4 * n ^ 2 := by
    dsimp [b]
    calc
      2 ^ (2 * t) = 2 ^ t * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hPowTUpper hPowTUpper
      _ = 4 * n ^ 2 := by ring
  have hPow5 : n ^ 5 ≤ 2 ^ (5 * t) := by
    calc
      n ^ 5 ≤ (2 ^ t) ^ 5 := Nat.pow_le_pow_left hPowT 5
      _ = 2 ^ (t * 5) := by rw [← Nat.pow_mul]
      _ = 2 ^ (5 * t) := by rw [Nat.mul_comm]
  have hpow7 := pow7_le_two_pow hn
  have hpow4 : n ^ 4 ≤ 2 ^ n := by
    calc
      n ^ 4 ≤ n ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ 2 ^ n := hpow7
  have hpowR : 2 ^ r ≤ n ^ 5 := by
    calc
      2 ^ r ≤ 2 ^ (5 * n.log2) := Nat.pow_le_pow_right (by norm_num : 0 < 2) hrSmall
      _ = 2 ^ (n.log2 * 5) := by rw [Nat.mul_comm]
      _ = (2 ^ n.log2) ^ 5 := by rw [Nat.pow_mul]
      _ ≤ n ^ 5 := Nat.pow_le_pow_left hkPow 5
  have hPowAB : 2 ^ a * 2 ^ b = 2 ^ h := by
    rw [← Nat.pow_add, haB]
  have hgMul : l * g ≤ 2 ^ b := by
    dsimp [g]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (2 ^ b) l
  have hCoverLt : 2 ^ b < (g + 1) * l := by
    dsimp [g]
    exact (Nat.div_lt_iff_lt_mul hlPos).mp (Nat.lt_succ_self _)
  have hCover : 2 ^ b ≤ (g + 1) * l := hCoverLt.le
  have hgBound : g ≤ 8 * n := by
    have hB8l : 2 ^ b ≤ (8 * n) * l := by
      calc
        2 ^ b ≤ 4 * n ^ 2 := hPowBUpper
        _ = 4 * (n * n) := by ring
        _ ≤ 4 * (n * (2 * l)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left n hNle2l)
        _ = (8 * n) * l := by ring
    dsimp [g]
    exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hB8l)
  have hgPlus : g + 1 ≤ 8 * n + 1 := Nat.add_le_add_right hgBound 1
  have hgPlusSmall : g + 1 ≤ 9 * n := by omega
  have hG2L : n ^ 2 * (g + 1) * 2 ^ l ≤ 9 * 2 ^ h := by
    have hnPow5 : n ^ 5 ≤ 2 ^ (5 * t) := hPow5
    have hEqL : 2 ^ (5 * t) * 2 ^ l = 2 ^ h := by
      have hlId : 5 * t + l = h := by dsimp [l]; omega
      rw [← Nat.pow_add, hlId]
    calc
      n ^ 2 * (g + 1) * 2 ^ l ≤ (9 * n ^ 3) * 2 ^ l := by
        apply Nat.mul_le_mul_right (2 ^ l)
        calc
          n ^ 2 * (g + 1) ≤ n ^ 2 * (9 * n) := Nat.mul_le_mul_left _ hgPlusSmall
          _ = 9 * n ^ 3 := by ring
      _ ≤ 9 * (2 ^ (5 * t) * 2 ^ l) := by
        calc
          9 * n ^ 3 * 2 ^ l = 9 * (n ^ 3 * 2 ^ l) := by ring
          _ ≤ 9 * (n ^ 5 * 2 ^ l) := Nat.mul_le_mul_left 9
            (Nat.mul_le_mul_right (2 ^ l)
              (Nat.pow_le_pow_right (by omega : 0 < n) (by omega)))
          _ ≤ 9 * (2 ^ (5 * t) * 2 ^ l) :=
            Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right (2 ^ l) hnPow5)
      _ = 9 * 2 ^ h := by rw [hEqL]
  have hCoeff : n ^ 2 * (g + 2) ≤ (n + 22 * t) * 2 ^ b := by
    have hDiff : n - l ≤ 10 * t := by omega
    have hProd : n * (n - l) ≤ 20 * t * l := by
      calc
        n * (n - l) ≤ n * (10 * t) := Nat.mul_le_mul_left n hDiff
        _ ≤ (2 * l) * (10 * t) := Nat.mul_le_mul_right (10 * t) hNle2l
        _ = 20 * t * l := by ring
    have hSquare : n ^ 2 ≤ l * (n + 20 * t) := by
      calc
        n ^ 2 = n * (l + (n - l)) := by
          rw [Nat.add_sub_of_le (by omega : l ≤ n)]
          simp [pow_two]
        _ = n * l + n * (n - l) := Nat.mul_add _ _ _
        _ ≤ n * l + 20 * t * l := Nat.add_le_add_left hProd _
        _ = l * (n + 20 * t) := by ring
    have hN2B : n ^ 2 ≤ 2 ^ b := hPowBLower
    have hNg : n ^ 2 * g ≤ (n + 20 * t) * 2 ^ b := by
      calc
        n ^ 2 * g ≤ (l * (n + 20 * t)) * g := Nat.mul_le_mul_right g hSquare
        _ = (n + 20 * t) * (l * g) := by ring
        _ ≤ (n + 20 * t) * 2 ^ b := Nat.mul_le_mul_left _ hgMul
    have hT : 20 * t + 2 ≤ 22 * t := by omega
    calc
      n ^ 2 * (g + 2) = n ^ 2 * g + 2 * n ^ 2 := by ring
      _ ≤ (n + 20 * t) * 2 ^ b + 2 * 2 ^ b :=
        Nat.add_le_add hNg (Nat.mul_le_mul_left 2 hN2B)
      _ = (n + 20 * t + 2) * 2 ^ b := by ring
      _ ≤ (n + 22 * t) * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
  have hTotalExact :
      SuperlinearMcsp.ColumnCost.total a b g l r w F =
        4 * 2 ^ a + 4 * 2 ^ b + 2 * (g + 1) * 2 ^ l +
          (h + w + F / 2 ^ h + 1) * (2 ^ a * (g + 2)) +
          8 * 2 ^ r + 4 + 3 * h := by
    simp [SuperlinearMcsp.ColumnCost.total, SuperlinearMcsp.ColumnCost.bank, haB]
    ring
  have hSelector :
      (h + w + F / 2 ^ h + 1) * (2 ^ a * (g + 2)) * n ^ 2 ≤
        (2 ^ h * w + F) * (n + 22 * t) +
          (h + 1) * 2 ^ h * (n + 22 * t) := by
    have hByCoeff := Nat.mul_le_mul_left (h + w + F / 2 ^ h + 1) hCoeff
    have hScaled := Nat.mul_le_mul_left (2 ^ a) hByCoeff
    have hReorder :
        (h + w + F / 2 ^ h + 1) * 2 ^ a * (n ^ 2 * (g + 2)) =
          (h + w + F / 2 ^ h + 1) * (2 ^ a * (g + 2)) * n ^ 2 := by ring
    have hRhsEq :
        (h + w + F / 2 ^ h + 1) * 2 ^ a * ((n + 22 * t) * 2 ^ b) =
          (h + w + F / 2 ^ h + 1) * 2 ^ h * (n + 22 * t) := by
      rw [← hPowAB]
      ring
    have hQuot : (F / 2 ^ h) * 2 ^ h ≤ F := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self F (2 ^ h)
    have hSplit :
        (h + w + F / 2 ^ h + 1) * 2 ^ h * (n + 22 * t) ≤
          (2 ^ h * w + F) * (n + 22 * t) +
            (h + 1) * 2 ^ h * (n + 22 * t) := by
      nlinarith [hQuot]
    calc
      (h + w + F / 2 ^ h + 1) * (2 ^ a * (g + 2)) * n ^ 2 =
          (h + w + F / 2 ^ h + 1) * 2 ^ a * (n ^ 2 * (g + 2)) := hReorder.symm
      _ ≤ (h + w + F / 2 ^ h + 1) * 2 ^ a * ((n + 22 * t) * 2 ^ b) :=
        Nat.mul_le_mul_left ((h + w + F / 2 ^ h + 1) * 2 ^ a) hCoeff
      _ = (h + w + F / 2 ^ h + 1) * 2 ^ h * (n + 22 * t) := hRhsEq
      _ ≤ (2 ^ h * w + F) * (n + 22 * t) +
          (h + 1) * 2 ^ h * (n + 22 * t) := hSplit
  have hSmallSlot :
      (h + 1) * (n + 22 * t) ≤ n ^ 2 + 45 * n * t := by
    have htpos : 1 ≤ t := by dsimp [t]; omega
    have hnpos : 1 ≤ n := by omega
    have hh : h + 1 ≤ n + 1 := by omega
    have hntN : n ≤ n * t := by simpa using Nat.mul_le_mul_left n htpos
    have hntT : t ≤ n * t := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left t hnpos
    calc
      (h + 1) * (n + 22 * t) ≤ (n + 1) * (n + 22 * t) := Nat.mul_le_mul_right _ hh
      _ = n ^ 2 + n + 22 * (n * t) + 22 * t := by ring
      _ ≤ n ^ 2 + 45 * (n * t) := by
        omega
      _ = n ^ 2 + 45 * n * t := by ring
  have hMainSmall :
      (h + 1) * 2 ^ h * (n + 22 * t) ≤
        2 ^ h * n ^ 2 + 23 * t * 2 ^ n := by
    have hBudgetPair : 2 ^ h * w + 2 ^ h * w ≤ 2 ^ n := by omega
    have hPowEq : 2 ^ n = 2 ^ h * 2 ^ r := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have hScaleW : 2 ^ h * n ≤ 2 ^ h * w := Nat.mul_le_mul_left _ hw
    have hScalePair : 2 ^ h * (2 * n) ≤ 2 ^ n := by
      calc
        2 ^ h * (2 * n) = 2 ^ h * n + 2 ^ h * n := by ring
        _ ≤ 2 ^ h * w + 2 ^ h * w := Nat.add_le_add hScaleW hScaleW
        _ ≤ 2 ^ n := hBudgetPair
    have h2nPow : 2 * n ≤ 2 ^ r := by
      have hMul : 2 ^ h * (2 * n) ≤ 2 ^ h * 2 ^ r := by
        calc
          2 ^ h * (2 * n) ≤ 2 ^ n := hScalePair
          _ = 2 ^ h * 2 ^ r := hPowEq
      exact Nat.le_of_mul_le_mul_left hMul (Nat.pow_pos (by decide : 0 < 2))
    have h45 : 45 * n ≤ 23 * 2 ^ r := by omega
    have hScaledSmall : 45 * n * t * 2 ^ h ≤ 23 * t * 2 ^ n := by
      have hMul := Nat.mul_le_mul_left (t * 2 ^ h) h45
      have hExp : 2 ^ r * 2 ^ h = 2 ^ n := by
        rw [← Nat.pow_add, Nat.add_comm, hEq]
      nlinarith [hMul, hExp]
    calc
      (h + 1) * 2 ^ h * (n + 22 * t) =
          2 ^ h * ((h + 1) * (n + 22 * t)) := by ring
      _ ≤ 2 ^ h * (n ^ 2 + 45 * n * t) := by
        exact Nat.mul_le_mul_left (2 ^ h) hSmallSlot
      _ = 2 ^ h * n ^ 2 + 45 * n * t * 2 ^ h := by ring
      _ ≤ 2 ^ h * n ^ 2 + 23 * t * 2 ^ n := Nat.add_le_add_left hScaledSmall _
  have hBase :
      (4 * 2 ^ a + 4 * 2 ^ b + 2 * (g + 1) * 2 ^ l + 8 * 2 ^ r + 4 + 3 * h) * n ^ 2 ≤
        53 * t * 2 ^ n := by
    have htpos : 1 ≤ t := by dsimp [t]; omega
    have hD : 4 * 2 ^ a * n ^ 2 ≤ 4 * 2 ^ h := by
      have hD0 : 2 ^ a * n ^ 2 ≤ 2 ^ h := by
        calc
          2 ^ a * n ^ 2 ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ hPowBLower
          _ = 2 ^ h := hPowAB
      calc
        4 * 2 ^ a * n ^ 2 = 4 * (2 ^ a * n ^ 2) := by ring
        _ ≤ 4 * 2 ^ h := Nat.mul_le_mul_left 4 hD0
    have hBTerm : 4 * 2 ^ b * n ^ 2 ≤ 16 * 2 ^ n := by
      calc
        4 * 2 ^ b * n ^ 2 ≤ 16 * n ^ 4 := by nlinarith [hPowBUpper]
        _ ≤ 16 * 2 ^ n := Nat.mul_le_mul_left 16 hpow4
    have hLTerm : 2 * (g + 1) * 2 ^ l * n ^ 2 ≤ 18 * 2 ^ h := by
      calc
        2 * (g + 1) * 2 ^ l * n ^ 2 = 2 * (n ^ 2 * (g + 1) * 2 ^ l) := by ring
        _ ≤ 2 * (9 * 2 ^ h) := Nat.mul_le_mul_left 2 hG2L
        _ = 18 * 2 ^ h := by ring
    have hRTerm : 8 * 2 ^ r * n ^ 2 ≤ 8 * 2 ^ n := by
      calc
        8 * 2 ^ r * n ^ 2 ≤ 8 * n ^ 7 := by nlinarith [hpowR]
        _ ≤ 8 * 2 ^ n := Nat.mul_le_mul_left 8 hpow7
    have hRest : (4 + 3 * h) * n ^ 2 ≤ 7 * 2 ^ n := by
      have hn7 : n ^ 3 ≤ n ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hRestCoeff : 4 + 3 * h ≤ 7 * n := by omega
      have hnSmall : (4 + 3 * h) * n ^ 2 ≤ 7 * n ^ 3 := by
        calc
          (4 + 3 * h) * n ^ 2 ≤ (7 * n) * n ^ 2 := Nat.mul_le_mul_right _ hRestCoeff
          _ = 7 * n ^ 3 := by ring
      calc
        (4 + 3 * h) * n ^ 2 ≤ 7 * n ^ 3 := hnSmall
        _ ≤ 7 * n ^ 7 := Nat.mul_le_mul_left 7 hn7
        _ ≤ 7 * 2 ^ n := Nat.mul_le_mul_left 7 hpow7
    have hDfinal : 4 * 2 ^ h ≤ 4 * 2 ^ n := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) hhLeN)
    have hLfinal : 18 * 2 ^ h ≤ 18 * 2 ^ n := Nat.mul_le_mul_left 18 (Nat.pow_le_pow_right (by decide) hhLeN)
    calc
      (4 * 2 ^ a + 4 * 2 ^ b + 2 * (g + 1) * 2 ^ l + 8 * 2 ^ r + 4 + 3 * h) * n ^ 2 ≤
          4 * 2 ^ h + 16 * 2 ^ n + 18 * 2 ^ h + 8 * 2 ^ n + 7 * 2 ^ n := by
        nlinarith [hD, hBTerm, hLTerm, hRTerm, hRest]
      _ ≤ 53 * t * 2 ^ n := by
        have hSmall : 4 * 2 ^ h + 18 * 2 ^ h ≤ 22 * 2 ^ n := by
          nlinarith [hDfinal, hLfinal]
        have hScale : 53 * 2 ^ n ≤ 53 * t * 2 ^ n := by
          calc
            53 * 2 ^ n = 53 * 1 * 2 ^ n := by ring
            _ ≤ 53 * t * 2 ^ n := by
              exact Nat.mul_le_mul_right (2 ^ n) (Nat.mul_le_mul_left 53 htpos)
        calc
          4 * 2 ^ h + 16 * 2 ^ n + 18 * 2 ^ h + 8 * 2 ^ n + 7 * 2 ^ n ≤
              22 * 2 ^ n + 16 * 2 ^ n + 8 * 2 ^ n + 7 * 2 ^ n := by omega
          _ = 53 * 2 ^ n := by ring
          _ ≤ 53 * t * 2 ^ n := hScale
  have hMain :
      (2 ^ h * w + F) * (n + 22 * t) + 2 ^ h * n ^ 2 + 23 * t * 2 ^ n ≤
        (2 ^ h * w + F + 2 ^ h * n) * n + 45 * t * 2 ^ n := by
    have hMainF : 2 ^ h * w + F ≤ 2 ^ n := by omega
    have hErr : (2 ^ h * w + F) * (22 * t) ≤ 22 * t * 2 ^ n := by
      calc
        (2 ^ h * w + F) * (22 * t) = 22 * t * (2 ^ h * w + F) := by ring
        _ ≤ 22 * t * 2 ^ n := Nat.mul_le_mul_left (22 * t) hMainF
    nlinarith [hErr]
  have hFinal :
      SuperlinearMcsp.ColumnCost.total a b g l r w F * n ^ 2 ≤
        (2 ^ h * w + F + 2 ^ h * n) * n + 98 * t * 2 ^ n := by
    rw [hTotalExact]
    calc
      (4 * 2 ^ a + 4 * 2 ^ b + 2 * (g + 1) * 2 ^ l +
          (h + w + F / 2 ^ h + 1) * (2 ^ a * (g + 2)) + 8 * 2 ^ r + 4 + 3 * h) * n ^ 2 =
          (h + w + F / 2 ^ h + 1) * (2 ^ a * (g + 2)) * n ^ 2 +
            (4 * 2 ^ a + 4 * 2 ^ b + 2 * (g + 1) * 2 ^ l +
              8 * 2 ^ r + 4 + 3 * h) * n ^ 2 := by ring
      _ ≤ (2 ^ h * w + F) * (n + 22 * t) +
            (h + 1) * 2 ^ h * (n + 22 * t) + 53 * t * 2 ^ n :=
        Nat.add_le_add hSelector hBase
      _ ≤ (2 ^ h * w + F + 2 ^ h * n) * n + 98 * t * 2 ^ n := by
        have hm := Nat.add_le_add_right hMain (53 * t * 2 ^ n)
        nlinarith [hm]
  have hBFinal : b + a = h := by omega
  refine ⟨a, b, g, l, ?_, hCover, ?_⟩
  · omega
  · have hFinal' : (SuperlinearMcsp.ColumnCost.total a b g l r w F * n) * n ≤
        (2 ^ h * w + F + 2 ^ h * n) * n + 200 * n.log2 * 2 ^ n := by
      have htLower : n.log2 ≤ t := by dsimp [t]; omega
      have htUpper : t ≤ 2 * n.log2 := by dsimp [t]; omega
      have hCoeff : 98 * t ≤ 200 * n.log2 := by omega
      have hnMul : SuperlinearMcsp.ColumnCost.total a b g l r w F * n ^ 2 =
          (SuperlinearMcsp.ColumnCost.total a b g l r w F * n) * n := by ring
      rw [hnMul] at hFinal
      exact hFinal.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ n) hCoeff) _)
    exact hFinal'

end SuperlinearMcsp.ColumnBounds
