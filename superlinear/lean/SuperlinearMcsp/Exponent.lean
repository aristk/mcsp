/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std
import SuperlinearMcsp.Growth

namespace SuperlinearMcsp.Exponent

private theorem succ_le_pow_two (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsmall : n + 2 ≤ 2 * (n + 1) := by omega
      calc
        n + 2 ≤ 2 * (n + 1) := hsmall
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

/-- With the explicit choice `α = 1 / A`, both the index budget and the
compression factor are absorbed for all sufficiently large dyadic exponents. -/
theorem explicit_alpha (b₀ C logBound k c A : Nat)
    (hA : 101 ≤ A) (hround : 10 * b₀ ≤ A)
    (hC : C ≤ 2 ^ logBound) (hfactor : 32 * logBound ≤ A) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      1 ≤ n / A ∧
      10 * (b₀ * (n / A)) ≤ n ∧
      c * C ^ (n / A) * (n + 1) ^ k ≤ 2 ^ (n / 16) := by
  have hApos : 0 < A := by omega
  rcases SuperlinearMcsp.Growth.polylog_absorbed c k 32 (by omega)
      with ⟨Npoly, hpoly⟩
  let N := max Npoly A
  refine ⟨N, ?_⟩
  intro n hn
  have hnpoly := hpoly n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hA_le : A ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  let s : Nat := n / A
  have hs_pos : 1 ≤ s := by
    apply (Nat.le_div_iff_mul_le hApos).2
    omega
  have hAs : A * s ≤ n := by
    dsimp [s]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self n A
  have hindex : 10 * (b₀ * s) ≤ n := by
    calc
      10 * (b₀ * s) = (10 * b₀) * s := by ac_rfl
      _ ≤ A * s := Nat.mul_le_mul_right s hround
      _ ≤ n := hAs
  have hscale_exp : logBound * s ≤ n / 32 := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 32)).2
    calc
      (logBound * s) * 32 = (32 * logBound) * s := by ac_rfl
      _ ≤ A * s := Nat.mul_le_mul_right s hfactor
      _ ≤ n := hAs
  have hCpow : C ^ s ≤ 2 ^ (logBound * s) := by
    calc
      C ^ s ≤ (2 ^ logBound) ^ s := Nat.pow_le_pow_left hC s
      _ = 2 ^ (logBound * s) := (Nat.pow_mul 2 logBound s).symm
  have hcombined : logBound * s + n / 32 ≤ n / 16 := by omega
  refine ⟨?_, hindex, ?_⟩
  · simpa [s] using hs_pos
  calc
    c * C ^ s * (n + 1) ^ k ≤ c * 2 ^ (logBound * s) * (n + 1) ^ k :=
      Nat.mul_le_mul_right ((n + 1) ^ k) (Nat.mul_le_mul_left c hCpow)
    _ = 2 ^ (logBound * s) * (c * (n + 1) ^ k) := by ac_rfl
    _ ≤ 2 ^ (logBound * s) * 2 ^ (n / 32) :=
      Nat.mul_le_mul_left _ (by simpa using hnpoly)
    _ = 2 ^ (logBound * s + n / 32) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ (n / 16) := Nat.pow_le_pow_right (by omega) hcombined

/-- A concrete denominator that satisfies the explicit compression and description
constraints using only the already fixed constants `b₀` and `C`. -/
def alphaDenominator (b₀ C : Nat) : Nat := max 101 (max (10 * b₀) (32 * C))

/-- Explicit `α = 1 / alphaDenominator b₀ C` works for every fixed polynomial
degree and coefficient once `n` is large enough. -/
theorem explicit_alpha_from_constants (b₀ C k c : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      1 ≤ n / alphaDenominator b₀ C ∧
      10 * (b₀ * (n / alphaDenominator b₀ C)) ≤ n ∧
      c * C ^ (n / alphaDenominator b₀ C) * (n + 1) ^ k ≤ 2 ^ (n / 16) := by
  have hC : C ≤ 2 ^ C := by
    have h := succ_le_pow_two C
    omega
  have hA : 101 ≤ alphaDenominator b₀ C := Nat.le_max_left _ _
  have hround : 10 * b₀ ≤ alphaDenominator b₀ C := by
    exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hfactor : 32 * C ≤ alphaDenominator b₀ C := by
    exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  exact explicit_alpha b₀ C C k c (alphaDenominator b₀ C) hA hround hC hfactor

/-- A fixed constant times the `H^(1/(8A))` routing allowance fits inside
the `H^(1/(4A))` budget, with the integer-floor margins made explicit. -/
theorem routing_exponent_fits (c A : Nat) (hA : 0 < A) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      c * 2 ^ (n / (8 * A) + 1) ≤ 2 ^ (n / (4 * A)) := by
  have hd16 : 0 < 16 * A := by omega
  have hd8 : 0 < 8 * A := by omega
  have hd4 : 0 < 4 * A := by omega
  rcases SuperlinearMcsp.Growth.polylog_absorbed c 0 (16 * A) hd16
      with ⟨Npoly, hpoly⟩
  let N := max Npoly (32 * A)
  refine ⟨N, ?_⟩
  intro n hn
  have hnpoly := hpoly n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hnlarge : 32 * A ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  let t : Nat := n / (16 * A)
  let q : Nat := n / (8 * A)
  let r : Nat := n / (4 * A)
  have htpos : 2 ≤ t := by
    apply (Nat.le_div_iff_mul_le hd16).2
    omega
  have htbound : t * (16 * A) ≤ n := by
    dsimp [t]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self n (16 * A)
  have hnUpper : n < (t + 1) * (16 * A) := by
    have hdiv : n / (16 * A) < t + 1 := by simp [t]
    exact (Nat.div_lt_iff_lt_mul hd16).mp hdiv
  have hqBound : q ≤ 2 * t + 1 := by
    have hcoef : 2 * 8 = 16 := by decide
    have hmul : n < (2 * (t + 1)) * (8 * A) := by
      calc
        n < (t + 1) * (16 * A) := hnUpper
        _ = (t + 1) * ((2 * 8) * A) := by rw [hcoef]
        _ = (t + 1) * (2 * (8 * A)) := by ac_rfl
        _ = (2 * (t + 1)) * (8 * A) := by ac_rfl
    have hdiv : n / (8 * A) < 2 * (t + 1) :=
      (Nat.div_lt_iff_lt_mul hd8).mpr hmul
    dsimp [q] at hdiv ⊢
    omega
  have hrBound : 4 * t ≤ r := by
    apply (Nat.le_div_iff_mul_le hd4).2
    calc
      (4 * t) * (4 * A) = t * (16 * A) := by
        have hcoef : 4 * 4 = 16 := by decide
        calc
          (4 * t) * (4 * A) = t * ((4 * 4) * A) := by ac_rfl
          _ = t * (16 * A) := by rw [hcoef]
      _ ≤ n := htbound
  have hexp : t + (q + 1) ≤ r := by
    omega
  have hconstant : c ≤ 2 ^ t := by
    simpa [t, Nat.pow_zero, Nat.mul_one] using hnpoly
  calc
    c * 2 ^ (q + 1) ≤ 2 ^ t * 2 ^ (q + 1) := Nat.mul_le_mul_right _ hconstant
    _ = 2 ^ (t + (q + 1)) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hexp

end SuperlinearMcsp.Exponent
