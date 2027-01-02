/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RoundEnd

/-!
# Width of an internal field in one restoration template

All powers of D are charged to the multiplicative part of the bound.
The potentially large common denominator affects only the additive term.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger
variable {H v : ℕ}

open Price Templates

theorem charge_le (f : FirstScale.Fixed H) : charge H ≤ (D H : ℝ) := by
  rw [charge,power_D]
  suffices (2:ℕ)^100 * FirstScale.factor H ≤ 2 ^ span H by exact_mod_cast this
  rw [FirstScale.factor, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := f.large
  have := Nat.log2_le_self H
  unfold span allowance
  omega

theorem d_one (H : ℕ) : (1:ℝ) ≤ D H := by exact_mod_cast D_pos H

theorem template_price (f : FirstScale.Fixed H) :
    charge H * (D H:ℝ) ^ (beta-1) * ((D H:ℝ) * D H) ≤ ((D H:ℝ)^32)^beta := by
  have h := d_one H
  have hk : (D H:ℝ)^(beta-1) ≤ D H :=
    (Real.rpow_le_rpow_of_exponent_le h
      (by linarith [parameters.2.1] : beta - 1 ≤ 1)).trans_eq (Real.rpow_one _)
  calc
    _ ≤ ((D H:ℝ)*D H) * (D H*D H:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (charge_le f) hk (by positivity) (by positivity))
        (by positivity)
    _ = (D H:ℝ)^4 := by ring
    _ ≤ (D H:ℝ)^32 := pow_le_pow_right₀ h (by decide)
    _ ≤ _ := Real.self_le_rpow_of_one_le (one_le_pow₀ h) parameters.1.le

theorem template_sum {X : Type} [Fintype X] (hX : Fintype.card X = D H)
    {d : X × X → ℕ} {m : ℕ} (hm : ∀ i, d i ≤ m) :
    energy beta d ≤ (D H:ℝ) * D H * (m:ℝ)^beta := by
  calc
    _ ≤ ∑ _ : X × X, (m:ℝ)^beta := Finset.sum_le_sum (fun i _ ↦
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm i) (by linarith [parameters.1]))
    _ = _ := by simp [Fintype.card_prod,hX]

theorem template_width (f : FirstScale.Fixed H) {X Y : Type} [Fintype X] [Fintype Y]
    (hX : Fintype.card X = D H) {d : X × X → ℕ} {u : Y → ℕ} {m J : ℕ}
    (hm : ∀ i, d i ≤ m) {M : ℝ} (hj : M ≤ (J:ℝ)^beta)
    (hu : energy beta u ≤ charge H * Flow.matrixRate X * energy beta d + M) (e : Y) :
    u e ≤ D H^32 * m + J := by
  have hb : 0 < beta := by linarith [parameters.1]
  have hc : 0 ≤ charge H := by unfold charge; positivity
  rw [Flow.matrixRate,hX] at hu
  have hs : (u e:ℝ)^beta ≤ energy beta u :=
    Finset.single_le_sum (f := fun i ↦ (u i:ℝ)^beta) (fun _ _ ↦ by positivity)
      (Finset.mem_univ e)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hb).mp
  refine (hs.trans hu).trans ?_
  refine le_trans (add_le_add ?_ hj) (Real.add_rpow_le_rpow_add
    (by positivity : 0 ≤ (D H:ℝ)^32 * m) (by positivity) parameters.1.le)
  refine (mul_le_mul_of_nonneg_left (template_sum hX hm) (by positivity)).trans ?_
  rw [← mul_assoc,Real.mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right (template_price f) (by positivity)

end SuperlinearMcsp.RegularNetwork.Family
