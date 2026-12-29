/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CommonLawWide
import DenseMcsp.ExposeFinal
import DenseMcsp.ThresholdWide

/-!
# Theorem 1 with the loss `11 w / n`, unconditionally

`main_three_wide` and `main_three_third_wide` take `ExactTree` and `WideLaw` as hypotheses. Both are
theorems (`exactTree`, `wideLaw`), so the hypotheses are discharged here.
-/

namespace DenseMcsp

open Research.B2

/-- `main_three_wide` with `ExactTree` and `WideLaw` discharged. -/
theorem main_three_wide_unconditional {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (3 - 11 * (wOf n : ℝ) / n) * 2 ^ n < (c i).cost :=
  main_three_wide exactTree wideLaw hn order coins q hq hsum c yes no

/-- `main_three_third_wide` with `ExactTree` and `WideLaw` discharged. -/
theorem main_three_third_wide_unconditional {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (3 - 11 * (wOf n : ℝ) / n) * 2 ^ n < (c i).cost :=
  main_three_third_wide exactTree wideLaw hn order coins q hq hsum c yes no

end DenseMcsp
