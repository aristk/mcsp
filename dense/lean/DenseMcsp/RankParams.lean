/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Numeric bookkeeping of Lemma 9

`TB₀ ≤ 2^{7u+14}`, `a₀ ≥ 2^{u+26}` give `(2TB₀+1) ≤ 2^{a₀}`, hence the total failure
probability `(2TB₀+1)2^{-2a₀}` is at most `2^{-a₀}`.
-/

namespace DenseMcsp

theorem seven_u_lt_a (u a : ℕ) (hu : 40 ≤ u) (ha : 2 ^ (u + 26) ≤ a) : 7 * u + 16 ≤ a := by
  have h1 : u + 1 < 2 ^ (u + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (u + 26) = 2 ^ 25 * 2 ^ (u + 1) := by rw [← pow_add]; ring_nf
  have h3 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  rw [h2, h3] at ha
  nlinarith

theorem failure_arith (u a T B0 : ℕ) (hu : 40 ≤ u) (ha : 2 ^ (u + 26) ≤ a)
    (hTB : T * B0 ≤ 2 ^ (7 * u + 14)) : 2 * (T * B0) + 1 ≤ 2 ^ a := by
  have h1 := seven_u_lt_a u a hu ha
  have h2 : 2 * 2 ^ (7 * u + 14) + 1 ≤ 2 ^ (7 * u + 16) := by
    have : 2 ^ (7 * u + 16) = 4 * 2 ^ (7 * u + 14) := by ring_nf
    have h0 : 1 ≤ 2 ^ (7 * u + 14) := Nat.one_le_two_pow
    omega
  have h3 : 2 ^ (7 * u + 16) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h1
  omega

end DenseMcsp
