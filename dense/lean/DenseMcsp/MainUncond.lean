/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CommonLawProof
import DenseMcsp.ExposeFinal
import DenseMcsp.Threshold

/-!
# The second bound of Theorem 1 and the first threshold with loss 28w/n

Here `exactTree` and `commonLaw` discharge the hypotheses of `Threshold.lean`.
The first bound of Theorem 1 uses `wideLaw` in `MainWide.lean`.
-/

namespace DenseMcsp

open Research.B2

/-- `main_three` with `ExactTree` and `CommonLaw` discharged. -/
theorem main_three_unconditional {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (n : ℝ) ^ 25) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (3 - 28 * (wOf n : ℝ) / n) * 2 ^ n < (c i).cost :=
  main_three exactTree commonLaw hn order coins q hq hsum c yes no

/-- `main_dense` with `ExactTree` and `CommonLaw` discharged. -/
theorem main_dense_unconditional {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (19987 * 2 ^ n / (20000 * n)) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (2 ^ 1000 * n)) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (19987 * 2 ^ n / (20000 * n)) →
      1 / 2 + (2 : ℝ) ^ (-((2 : ℝ) ^ n / (2 ^ 1000 * n)) - 1) ≤
        ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (2994149999 / 1000000000 : ℝ) * 2 ^ n < (c i).cost :=
  main_dense exactTree commonLaw hn order coins q hq hsum c yes no

/-- `main_three_third` with `ExactTree` and `CommonLaw` discharged. -/
theorem main_three_third_unconditional {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (2 ^ n / n) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (2 ^ n / n) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (3 - 28 * (wOf n : ℝ) / n) * 2 ^ n < (c i).cost :=
  main_three_third exactTree commonLaw hn order coins q hq hsum c yes no

/-- `main_dense_third` with `ExactTree` and `CommonLaw` discharged. -/
theorem main_dense_third_unconditional {n : ℕ} (hn : 2 ^ 128 ≤ n)
    (order : Fin (2 ^ n) ≃ Bits n) {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit (2 ^ n))
    (yes : ∀ x : Table n, MCSP x (19987 * 2 ^ n / (20000 * n)) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x : Table n, ¬ MCSP x (19987 * 2 ^ n / (20000 * n)) →
      2 / 3 ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i) :
    ∃ i ∈ coins, 0 < q i ∧ (2994149999 / 1000000000 : ℝ) * 2 ^ n < (c i).cost :=
  main_dense_third exactTree commonLaw hn order coins q hq hsum c yes no

end DenseMcsp
