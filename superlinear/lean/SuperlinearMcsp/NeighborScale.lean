/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Neighbors

/-!
# Integer parameters for common neighborhoods

Floors in the density loss can be kept throughout the finite argument.
Rounding the size of the selected family upwards is useful for applying
the real-power concentration bound without a change of constants.
-/

namespace SuperlinearMcsp.Neighbors

open Finset
open scoped Classical

set_option exponentiation.threshold 300

def allowance (T : ℕ) := T / 2 ^ 264
def loss (T : ℕ) := T / 2 ^ 85
def fine (T : ℕ) := T / 2 ^ 170

theorem slack {T : ℕ} (ht : 2 ^ 264 ≤ T) : 13 + 9 * allowance T ≤ loss T := by
  unfold allowance loss
  omega

theorem exponents {T : ℕ} (ht : 2 ^ 264 ≤ T) :
    (T - fine T + 1) + allowance T * 13 * 2 ^ 88 ≤ T ∧
    (T + allowance T) * 3 ≤ loss T * 2 ^ 88 := by
  unfold allowance loss fine
  omega

theorem kept_scale {T : ℕ} (ht : 2 ^ 264 ≤ T) :
    (2 ^ (T - fine T) + 1) * ((2 ^ allowance T) ^ 13) ^ (2 ^ 88) ≤ 2 ^ T := by
  have hp : 0 < 2 ^ (T - fine T) := Nat.two_pow_pos _
  have hh : 2 ^ (T - fine T) + 1 ≤ 2 ^ (T - fine T + 1) := by
    rw [pow_succ]
    omega
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  rw [← pow_mul 2 (allowance T) 13, ← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (exponents ht).1

theorem bad_scale {T : ℕ} (ht : 2 ^ 264 ≤ T) :
    (2 ^ T * 2 ^ allowance T) ^ 3 ≤ (2 ^ loss T) ^ (2 ^ 88) := by
  rw [← pow_add, ← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (exponents ht).2

variable {A : Type*} [Fintype A]

theorem family (T : ℕ) (ht : 2 ^ 264 ≤ T)
    (lo : 2 ^ T ≤ Fintype.card A) (hi : Fintype.card A ≤ 2 ^ T * 2 ^ allowance T)
    (s : A → Finset (A × A))
    (h : (2 ^ T) ^ 3 ≤ (2 ^ allowance T) ^ 10 * ∑ i, (s i).card) :
    ∃ (F : Finset A) (b : A × A), 2 ^ (T - fine T) ≤ F.card ∧
      (∀ i ∈ F, b ∈ s i) ∧ ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
        2 ^ T * 2 ^ T ≤ 2 ^ loss T * (common s (x,y,z)).card := by
  have : Nonempty A := Fintype.card_pos_iff.mp ((Nat.two_pow_pos _).trans_le lo)
  have he : Fintype.card A * Fintype.card (A × A) ≤
      (2 ^ allowance T) ^ 13 * ∑ i, (s i).card := by
    rw [Fintype.card_prod]
    calc
      _ = Fintype.card A ^ 3 := by ring
      _ ≤ (2 ^ T * 2 ^ allowance T) ^ 3 := Nat.pow_le_pow_left hi _
      _ = (2 ^ allowance T) ^ 3 * (2 ^ T) ^ 3 := by rw [mul_pow, Nat.mul_comm]
      _ ≤ _ := by
        refine (Nat.mul_le_mul_left _ h).trans ?_
        rw [← mul_assoc, ← pow_add]
  let n : ℕ := 2 ^ 88 - 1
  have hn : n + 1 = 2 ^ 88 := by decide
  have hk : (2 ^ (T - fine T) + 1) * ((2 ^ allowance T) ^ 13) ^ (n + 1) ≤
      Fintype.card A := by rw [hn]; exact (kept_scale ht).trans lo
  have hb : Fintype.card A ^ 3 ≤ (2 ^ loss T) ^ (n + 1) := by
    rw [hn]
    exact (Nat.pow_le_pow_left hi _).trans (bad_scale ht)
  obtain ⟨F, b, hf, hall, hr⟩ :=
    choose s (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.two_pow_pos _) he hk hb
  refine ⟨F, b, hf, hall, ?_⟩
  intro x hx y hy z hz
  have := hr x hx y hy z hz
  rw [Fintype.card_prod] at this
  exact (Nat.mul_le_mul lo lo).trans this

end SuperlinearMcsp.Neighbors
