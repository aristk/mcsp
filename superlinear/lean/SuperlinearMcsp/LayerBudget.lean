/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Iteration
import SuperlinearMcsp.SharedEnergy

/-!
# A uniform bound on the number of shared bits

The constant is selected before the large length. Each term in the sum
gets the same bound, irrespective of how its layout was selected.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger
variable {H v : ℕ}

open Price

def startEnergy (H P w : ℕ) :=
  (baseDegree H:ℝ)^beta * (P:ℝ)^beta * (w:ℝ)^beta

def room (H J : ℕ) := (baseDegree H:ℝ)^beta + 2 * roundLoss H J

set_option maxRecDepth 4096 in
theorem limit_constant (H J : ℕ) : ∃ c : ℕ, 1 ≤ c ∧ room H J ≤ (c:ℝ)^beta := by
  obtain ⟨c,hc⟩ := exists_nat_gt (max 1 (room H J))
  have h : (1:ℝ) ≤ c := le_trans (le_max_left _ _) hc.le
  exact ⟨c,by exact_mod_cast h,(le_trans (le_max_right _ _) hc.le).trans
    (Real.self_le_rpow_of_one_le h parameters.1.le)⟩

theorem loss_multiplier (s : ℕ) : (1/4:ℝ)^s * ((2^s:ℕ):ℝ)^beta ≤ 1 := by
  have hh : (1:ℝ) ≤ ((2^s:ℕ):ℝ) := by exact_mod_cast Nat.two_pow_pos s
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hh parameters.2.1.le)
    (by positivity : 0 ≤ (1/4:ℝ)^s)).trans ?_
  rw [Real.rpow_two,Nat.cast_pow,Nat.cast_ofNat,pow_right_comm,← mul_pow]
  norm_num

theorem shared_power {s P w c J : ℕ} (hw : 2^s ≤ w) (hc : room H J ≤ (c:ℝ)^beta) :
    declining H J s P (startEnergy H P w) * ((2^s:ℕ):ℝ)^beta ≤
      ((c * P * w:ℕ):ℝ)^beta := by
  have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((2^s:ℕ):ℝ))
    (by exact_mod_cast hw : ((2^s:ℕ):ℝ) ≤ w) (by linarith [parameters.1] : 0 ≤ beta)
  have hk := roundLoss_nonneg H J
  have hb : 0 ≤ startEnergy H P w := by unfold startEnergy; positivity
  calc
    _ = ((1/4:ℝ)^s * ((2^s:ℕ):ℝ)^beta) * startEnergy H P w +
        (2 * roundLoss H J * (P:ℝ)^beta) * ((2^s:ℕ):ℝ)^beta := by unfold declining; ring
    _ ≤ 1 * startEnergy H P w + (2 * roundLoss H J * (P:ℝ)^beta) * (w:ℝ)^beta :=
      add_le_add (mul_le_mul_of_nonneg_right (loss_multiplier s) hb)
        (mul_le_mul_of_nonneg_left h (by positivity))
    _ = room H J * ((P:ℝ)^beta * (w:ℝ)^beta) := by unfold startEnergy room; ring
    _ ≤ (c:ℝ)^beta * ((P:ℝ)^beta * (w:ℝ)^beta) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      rw [Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),mul_assoc]

variable [Fintype V] [Fintype E]

theorem shared_bound (A : Family R V E p d) {s P w c J : ℕ}
    (hw : 2^s ≤ w) (hc : room H J ≤ (c:ℝ)^beta)
    (hb : A.EnergyBound (declining H J s P (startEnergy H P w))) :
    ∀ i, (∑ e, A.width i e) * 2^s ≤ c * P * w := by
  intro i
  exact (A.shape i).shared_len _ _ _ ((mul_le_mul_of_nonneg_right (hb i) (by positivity)).trans
    (shared_power hw hc))

end SuperlinearMcsp.RegularNetwork.Family
