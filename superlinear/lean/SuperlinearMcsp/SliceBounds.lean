/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BoundaryScale

/-!
# Integer margins for counting tables and splitting addresses
-/

noncomputable section

namespace SuperlinearMcsp.BoundaryScale

open NearBoundary

set_option exponentiation.threshold 300

/-- Subtract the integral part of the bound before rounding. This works
even when the allowed excess contains less than one whole bit. -/
theorem counted_volume {n b k w F : ℕ} {lam : ℝ} (hlam : lam = 1 / 2^272)
    (h : (n+8)*(b : ℝ) ≤ F + (1 + 8*lam)*transmittedBits k w) :
    b*n + 8*b ≤ F + (k*w + (k*w)/2^264) := by
  let a := b*n + 8*b
  let z := F + k*w
  rw [← Nat.add_assoc]
  apply Nat.sub_le_iff_le_add'.mp
  change a - z ≤ k*w / 2^264
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^264)).mpr
  by_cases haz : z ≤ a
  · have hh : (a : ℝ) ≤ z + 8*lam*((k*w : ℕ) : ℝ) := by
      unfold transmittedBits at h
      dsimp [a,z]
      push_cast
      linarith
    have hc : 8*lam*(2:ℝ)^264 ≤ 1 := by rw [hlam]; norm_num
    have he : (((a-z : ℕ)*2^264 : ℕ) : ℝ) ≤ ((k*w : ℕ) : ℝ) := by
      rw [Nat.cast_mul,Nat.cast_sub haz,Nat.cast_pow,Nat.cast_ofNat]
      calc
        _ ≤ 8*lam*((k*w : ℕ) : ℝ)*2^264 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (8*lam*2^264)*((k*w : ℕ) : ℝ) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hc
    exact_mod_cast he
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge haz)]

/-- The first whole logarithmic bit pays for the constant part of the
address budget. The remaining estimate also bounds the lookup overhead. -/
theorem margin_room {n K B : ℕ} {lam m : ℝ} (hn : 2 ≤ n) (hlam : 0 < lam)
    (hB : 32 + (K : ℝ) ≤ lam*B) (hb : (B : ℝ)*n.log2 ≤ m*n) :
    2 ≤ lam*m*n ∧ (K : ℝ)*n.log2*2^n/n ≤ lam*m*2^n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlo : (1:ℝ) ≤ n.log2 := by
    exact_mod_cast (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  have h : (32+(K : ℝ))*n.log2 ≤ lam*m*n := by
    calc
      _ ≤ lam*B*n.log2 := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = lam*((B : ℝ)*n.log2) := mul_assoc _ _ _
      _ ≤ lam*(m*n) := mul_le_mul_of_nonneg_left hb hlam.le
      _ = _ := (mul_assoc _ _ _).symm
  have hc : (K : ℝ)*n.log2 ≤ lam*m*n := by linarith
  refine ⟨by linarith [show (0:ℝ) ≤ (K : ℝ)*n.log2 by positivity],?_⟩
  apply (div_le_iff₀ hn').mpr
  rw [mul_right_comm (lam*m)]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- The suffix of the address has logarithmic length, uniformly in the
margin, once λmn ≥ 2. -/
theorem column_length {n h k : ℕ} {lam m : ℝ} (hn : 2 ≤ n) (hh : h ≤ n)
    (hm : 2 ≤ lam*m*n) (hk : lam*m*2^n / (2*n) ≤ (k : ℝ)) (he : k = 2^h) :
    n-h ≤ 5*n.log2 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlo : (2:ℝ)^n ≤ k*(n:ℝ)^2 := by
    have e := (div_le_iff₀ (by positivity : 0 < 2*(n:ℝ))).mp hk
    linarith [mul_le_mul_of_nonneg_right e hn'.le,
      mul_le_mul_of_nonneg_right hm (by positivity : (0:ℝ) ≤ 2^n)]
  have he' : 2^(n-h) ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos h)
    rw [← pow_add,Nat.add_sub_of_le hh,← he]
    exact_mod_cast hlo
  have hhi : n^2 ≤ 2^((n.log2+1)*2) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_log2_self.le _
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (he'.trans hhi)
  have : 1 ≤ n.log2 := (Nat.le_log2 (by omega : n ≠ 0)).mpr hn
  omega

end SuperlinearMcsp.BoundaryScale
