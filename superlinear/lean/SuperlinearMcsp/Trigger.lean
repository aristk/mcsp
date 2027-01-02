/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Price
import SuperlinearMcsp.Exponent

/-!
# An explicit sufficient condition for the first length

At a single scale H₀ the graph and load estimates must supply a bound
on d₀ and the restoration cost C*. This file isolates exactly the bounds
needed for the repetition count, the degree cutoff and the copy bits.
No existence of a short routing test is assumed by the arithmetic itself.
-/

namespace SuperlinearMcsp.Trigger

open Price

/-- A fixed block of steps halves the leading energy before degree restoration. -/
def steps : ℕ := 2 ^ 40

theorem halving : rho ^ steps ≤ 1 / 2 := by
  let e : ℝ := 1 / 2 ^ 40
  have he : 0 < e := by norm_num [e]
  have hr : rho = 1 - e := parameters.2.2.2.2
  have hr₀ : 0 ≤ rho := by rw [hr]; norm_num [e]
  have h : 1 + ↑steps * e ≤ (1 + e) ^ steps :=
    one_add_mul_le_pow (by linarith : -2 ≤ e) steps
  have two : 1 + ↑steps * e = 2 := by norm_num [steps, e]
  have heq : rho * (1 + e) ≤ 1 := by rw [hr]; nlinarith
  have both : rho ^ steps * 2 ≤ 1 := by
    calc
      _ ≤ rho ^ steps * (1 + e) ^ steps :=
        mul_le_mul_of_nonneg_left (two ▸ h) (pow_nonneg hr₀ _)
      _ = (rho * (1 + e)) ^ steps := (mul_pow ..).symm
      _ ≤ (1 : ℝ) ^ steps := pow_le_pow_left₀ (by positivity) heq _
      _ = 1 := one_pow _
  linarith

theorem restored {c : ℝ} {e : ℕ} (hc : 0 ≤ c) (h : 4 * c ≤ (2 : ℝ) ^ e) :
    c * rho ^ (steps * e) ≤ 1 / 4 := by
  have hr : 0 ≤ rho := by rw [parameters.2.2.2.2]; norm_num
  rw [pow_mul]
  have hpow := pow_le_pow_left₀ (pow_nonneg hr steps) halving e
  apply le_trans (mul_le_mul_of_nonneg_left hpow hc)
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity)
    (by norm_num)]
  linarith

/-- Recurrence for the binary logarithm of the degree. -/
def degreeBits (g : ℕ) : ℕ → ℕ
  | 0 => g
  | r + 1 => 3 + 4 * degreeBits g r

theorem degree_formula (g r : ℕ) : degreeBits g r + 1 = 4 ^ r * (g + 1) := by
  induction r with
  | zero => simp [degreeBits]
  | succ r ih =>
      rw [degreeBits, pow_succ, Nat.mul_comm (4 ^ r) 4, Nat.mul_assoc, ← ih]
      omega

/-- The factor 4^r is paid for in log H₀, with no unspecified exponent. -/
theorem degree_room {g r H : ℕ} (h : 2 * r + g ≤ H.log2) (hH : H ≠ 0) :
    degreeBits g r + 1 ≤ H := by
  rw [degree_formula]
  calc
    _ ≤ 4 ^ r * 2 ^ g := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * r + g) := by rw [pow_add, pow_mul]; rfl
    _ ≤ 2 ^ H.log2 := Nat.pow_le_pow_right (by decide) h
    _ ≤ H := Nat.log2_self_le hH

/-- The price of a restoration with degree ≤ 2^16 B and K ≤ 2^100 B.
Only numerical bounds on the already constructed graph enter here. -/
theorem restoration_cost {B d K : ℝ} (hb : 1 ≤ B) (hd : 1 ≤ d)
    (hd' : d ≤ 2 ^ 16 * B) (hk : 0 ≤ K) (hk' : K ≤ 2 ^ 100 * B) :
    4 * (d ^ (beta - 1) * (1 + 2 * K)) ≤ 2 ^ 128 * B ^ 2 := by
  have hB : 0 ≤ B := by linarith
  have hd0 : 0 < d := by linarith
  have hdl : d ^ (beta - 1) ≤ 2 ^ 16 * B := by
    have := Real.rpow_le_rpow_of_exponent_le hd
      (show beta - 1 ≤ 1 by linarith [parameters.2.1])
    rw [Real.rpow_one] at this
    exact this.trans hd'
  have hkl : 1 + 2 * K ≤ 2 ^ 102 * B := by linarith
  have prod := mul_le_mul hdl hkl (by positivity) (by positivity)
  linarith [sq_nonneg B]

/-- Test allowance at scale H₀ is 2^u, i.e. at most H₀^(2^-43). -/
def allowance (H : ℕ) := H.log2 / 2 ^ 43

def blocks (H : ℕ) := 128 + 2 * allowance H

def rounds (H : ℕ) := steps * blocks H

theorem fits {H g : ℕ} (hH : 2 ^ 50 ≤ H.log2) (hg : g ≤ 128 + allowance H) :
    degreeBits g (rounds H) + 1 ≤ H := by
  apply degree_room _ (by intro h; subst H; norm_num at hH)
  unfold rounds steps blocks allowance
  unfold allowance at hg
  omega

/-- One admissible length suffices for both conditions of section 13.2.
Here g = log₂ d₀. The hypotheses on d₀ and K are separate from existence
of the graph that supplies them. -/
theorem sufficient {H g : ℕ} {B K : ℝ} (hH : 2 ^ 50 ≤ H.log2)
    (hb : 1 ≤ B) (hb' : B ≤ (2 : ℝ) ^ allowance H)
    (hd : (2 : ℝ) ^ g ≤ 2 ^ 16 * B)
    (hk : 0 ≤ K) (hk' : K ≤ 2 ^ 100 * B) :
    degreeBits g (rounds H) + 1 ≤ H ∧
    ((2 : ℝ) ^ g) ^ (beta - 1) * (1 + 2 * K) * rho ^ rounds H ≤ 1 / 4 := by
  constructor
  · have hg : (2 : ℝ) ^ g ≤ (2 : ℝ) ^ (16 + allowance H) := by
      rw [pow_add]
      exact hd.trans (mul_le_mul_of_nonneg_left hb' (by positivity))
    have hg' := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hg
    exact fits hH (by omega)
  · apply restored (e := blocks H) (by positivity)
    have hB := pow_le_pow_left₀ (by linarith : 0 ≤ B) hb' 2
    apply (restoration_cost hb (one_le_pow₀ (by norm_num)) hd hk hk').trans
    unfold blocks
    rw [pow_add, Nat.mul_comm 2 (allowance H), pow_mul]
    exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- Copy-index cost of the grouping steps alone. -/
def groupedBits (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => groupedBits g r + (3 + 3 * degreeBits g r)

theorem telescoping (g r : ℕ) : g + groupedBits g r = degreeBits g r := by
  induction r with
  | zero => simp [degreeBits, groupedBits]
  | succ r ih =>
      rw [groupedBits, degreeBits]
      omega

theorem copy_bits {H g b : ℕ} (hfit : degreeBits g (rounds H) + 1 ≤ H) (hb : b ≤ H) :
    H + b + groupedBits g (rounds H) ≤ 3 * H := by
  have := telescoping g (rounds H)
  omega

/-- A concrete denominator for eventual alpha at a fixed H₀. -/
def denominator (H : ℕ) := 2 ^ 24 * H

/-- The exponential-in-s part of the description cost is isolated as C.
Fixed multiplicative overheads outside C^s may be arbitrary. -/
theorem alpha_of_scale {H b₀ C : ℕ} (hH : 1 ≤ H) (hb : b₀ ≤ 3 * H)
    (hC : C ≤ 2 ^ (2 ^ 17 * H)) (k c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      1 ≤ n / denominator H ∧
      10 * (b₀ * (n / denominator H)) ≤ n ∧
      c * C ^ (n / denominator H) * (n + 1) ^ k ≤ 2 ^ (n / 16) := by
  apply Exponent.explicit_alpha b₀ C (2 ^ 17 * H) k c _ _ _ hC <;> unfold denominator <;> omega

end SuperlinearMcsp.Trigger
