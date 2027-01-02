/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Nat.Choose.Factorization

/-!
# A small characteristic avoiding all denominators

The local rules at a fixed earlier length and a later length must be interpreted
in the same field. We need a prime avoiding a prescribed nonzero product, with
bit length logarithmic in the bit length of that product.
-/

namespace SuperlinearMcsp.SmallPrime

theorem central_lower (m : ℕ) (hm : 4 ≤ m) : 2 ^ m < m.centralBinom := by
  have he : 4 ^ m = 2 ^ m * 2 ^ m := by rw [← Nat.mul_pow]
  have h := Nat.four_pow_lt_mul_centralBinom m hm
  rw [he] at h
  by_contra hb
  exact Nat.not_le_of_lt h
    (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_of_not_gt hb))

/-- If all small primes divide D, each valuation of the central binomial
coefficient is covered by the same modest power of D. -/
theorem central_dvd {m D b : ℕ} (hm : 0 < m) (hD : 0 < D) (hb : 2 * m ≤ 2 ^ b)
    (h : ∀ p : ℕ, Nat.Prime p → p ≤ 2 * m → p ∣ D) :
    m.centralBinom ∣ D ^ b := by
  apply (Nat.factorization_le_iff_dvd (Nat.centralBinom_ne_zero _)
    (Nat.ne_of_gt (Nat.pow_pos hD))).mp
  intro p
  by_cases hv : 0 < m.centralBinom.factorization p
  · have hp : Nat.Prime p := by
      by_contra hn
      rw [Nat.factorization_eq_zero_of_not_prime _ hn] at hv
      exact Nat.lt_irrefl _ hv
    have hpd := hp.factorization_pos_of_dvd (Nat.ne_of_gt hD)
      (h p hp (Nat.le_two_mul_of_factorization_centralBinom_pos hv))
    have hvb : m.centralBinom.factorization p ≤ b := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      refine Nat.le_trans (Nat.pow_le_pow_left hp.two_le _) ?_
      exact (Nat.pow_factorization_choose_le (by omega : 0 < 2 * m)).trans hb
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    exact Nat.le_trans hvb (Nat.le_mul_of_pos_right _ hpd)
  · exact Nat.le_trans (Nat.le_of_not_gt hv) (Nat.zero_le _)

theorem scale (a : ℕ) : 2 ^ a * (2 * a + 5) < 2 ^ (2 * a + 4) := by
  rw [show 2 * a + 4 = a + (a + 4) by omega, Nat.pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [Nat.pow_add]
  have h : a < 2 ^ a := Nat.lt_two_pow_self
  omega

/-- A nonzero integer of at most 2^a bits admits a nondivisor prime
with at most 2a+6 bits. No prime number asymptotic is needed. -/
theorem avoiding {D a : ℕ} (hD : 0 < D) (hsize : D ≤ 2 ^ (2 ^ a)) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ 2 ^ (2 * a + 5) ∧ ¬ p ∣ D := by
  let m := 2 ^ (2 * a + 4)
  have hm : 4 ≤ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 2 * a + 4)
  have hb : 2 * m = 2 ^ (2 * a + 5) := by
    unfold m
    rw [Nat.mul_comm, ← Nat.pow_succ]
  by_contra h
  have hdvd : m.centralBinom ∣ D ^ (2 * a + 5) := by
    apply central_dvd (by omega) hD (Nat.le_of_eq hb)
    intro p hp hle
    exact Classical.byContradiction fun hn ↦ h ⟨p, hp, hle.trans_eq hb, hn⟩
  have hl := Nat.le_of_dvd (Nat.pow_pos hD) hdvd
  have hu : D ^ (2 * a + 5) < 2 ^ m := by
    refine Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hsize _) ?_
    rw [← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (scale a)
  exact Nat.lt_irrefl _ ((central_lower _ hm).trans_le (hl.trans (Nat.le_of_lt hu)))

end SuperlinearMcsp.SmallPrime
