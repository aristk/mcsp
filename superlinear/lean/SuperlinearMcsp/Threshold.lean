/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Claims

/-!
# Real logarithms and the exact middle threshold
-/

noncomputable section

namespace SuperlinearMcsp.Claims

open Research.B2

variable {n : ℕ} {idx : Fin (2 ^ n) ≃ (Fin n → Bool)} {outer : Circuit (2 ^ n)}

/-- The integer test admits every fraction covered by the real logarithm. -/
theorem real_margin {m : ℝ} {B : ℕ} (hn : 0 < n)
    (h : ((B : ℝ) + 1) * (Real.log n / Real.log 2) ≤ m * n) :
    (B : ℝ) * n.log2 ≤ m * n := by
  have hp : (2 : ℝ) ^ n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have hw := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hl
  exact (mul_le_mul (by linarith : (B : ℝ) ≤ B+1) hw (by positivity) (by positivity)).trans h

theorem middle_floor (hn : 0 < n) :
    ⌊(1 / 2 : ℝ) * 2 ^ n / n⌋₊ = 2 ^ n / (2 * n) := by
  have hd : 0 < 2*n := by omega
  have hd' : (0 : ℝ) < 2*n := by positivity
  rw [show (1 / 2 : ℝ) * 2 ^ n / n = 2 ^ n / (2 * n) by ring]
  apply (Nat.floor_eq_iff (by positivity)).mpr
  rw [le_div_iff₀ hd',div_lt_iff₀ hd']
  constructor
  · exact_mod_cast Nat.div_mul_le_self (2^n) (2*n)
  · exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (2^n / (2*n)))

theorem solves_middle (hn : 0 < n)
    (h : ∀ X : Table n, outer.eval (fun i ↦ X (idx i)) = true ↔ MCSP X (2^n / (2*n))) :
    Solves n (1/2) (1/2) idx outer := by
  have hh : ⌊(1 / 2 : ℝ) * 2 ^ n / n⌋₊ ≤ ⌊(1/2 + lam * (1/2)) * (2 : ℝ)^n / n⌋₊ := by
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_add_of_nonneg_right (mul_nonneg lam_pos.le (by norm_num))
  rw [middle_floor hn] at hh
  intro X
  constructor
  · intro hx
    apply (h X).mpr
    rwa [middle_floor hn] at hx
  · intro hx
    obtain ⟨C,hC,hcost⟩ := (h X).mp hx
    exact ⟨C,hC,hcost.trans hh⟩

end SuperlinearMcsp.Claims
