/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GroupRounds
import SuperlinearMcsp.FirstScale

/-!
# Grouping and splitting for the first part of a compression round

A power of two many parallel edges raise the last grouping degree to D.
The same small collection of layouts works for all summands.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger
variable {H v : ℕ}

def span (H : ℕ) := H + H.log2

def bundle (H : ℕ) := groupedBits (FirstScale.initial H) (rounds H)

def D (H : ℕ) := FirstScale.positions H

def baseDegree (H : ℕ) := 2 ^ FirstScale.initial H

def splitLoss (H : ℕ) := loss (FirstScale.initial H) (rounds H) + (D H : ℝ)^Price.beta

theorem splitLoss_nonneg (H : ℕ) : 0 ≤ splitLoss H :=
  add_nonneg (loss_nonneg _ _) (by positivity)

theorem power_D (H : ℕ) : D H = 2 ^ span H := (pow_add _ _ _).symm

theorem D_pos (H : ℕ) : 0 < D H := by rw [power_D]; exact Nat.two_pow_pos _

theorem D_large (f : FirstScale.Fixed H) : 2 ≤ D H := by
  rw [power_D]
  refine Nat.one_lt_pow ?_ (by decide)
  have := f.large
  unfold span
  omega

theorem split_bits (f : FirstScale.Fixed H) :
    degreeBits (FirstScale.initial H) (rounds H) ≤ span H := by
  have := f.contraction.1
  unfold span
  omega

theorem bundle_le (f : FirstScale.Fixed H) : 2^bundle H ≤ D H := by
  rw [power_D]
  apply Nat.pow_le_pow_right (by decide)
  have := split_bits f
  rw [← telescoping] at this
  unfold bundle
  omega

theorem power_positions [Fintype V] (hp : p ≤ g) :
    (Fintype.card (Group p V) : ℝ)^Price.beta ≤ (Fintype.card (Group g V) : ℝ)^Price.beta :=
  Real.rpow_le_rpow (by positivity) (by exact_mod_cast positions_le (V := V) hp)
    (by linarith [Price.parameters.1])

variable [Fintype V] [Fintype E] [CommSemiring R]

theorem round_start (f : FirstScale.Fixed H) (A : Family R V E p (baseDegree H))
    (h : p = g + FirstScale.consumed H) (hg : 0 < g)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol R v)
    {m : ℕ} {b : ℝ} (hm : A.Bound m) (hb : A.EnergyBound b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family R V F (g + span H) (D H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ∧
      B.Bound (D H * m) ∧ B.EnergyBound (Price.rho ^ rounds H * b +
        splitLoss H * (A.positions:ℝ)^Price.beta) := by
  have hu : p = g + span H + bundle H := by rw [h, Nat.add_assoc]; rfl
  have ht : 2 ≤ FirstScale.initial H := by unfold FirstScale.initial; omega
  obtain ⟨F,fi,B,hB,hcB,hwB,_,heB⟩ := groups A (rounds H) hu (by omega) ht hv hv' protocol hm hb
  let k := 2^(span H - degreeBits (FirstScale.initial H) (rounds H))
  have hk : D H = 2^degreeBits (FirstScale.initial H) (rounds H) * k := by
    unfold k
    rw [← pow_add,Nat.add_sub_of_le (split_bits f),power_D]
  obtain ⟨C,hC,hcC,hwC,heC⟩ := B.expand_exists hk (Nat.two_pow_pos _) hwB heB
  refine ⟨_,_,C,hC.trans hB,hcC.le.trans (hcB.trans (Nat.mul_le_mul_left _ (bundle_le f))),
    fun i e ↦ (hwC i e).trans (Nat.mul_le_mul_right _ (bundle_le f)),?_⟩
  intro i
  rw [splitLoss,add_mul,← add_assoc]
  have hp : (B.positions:ℝ)^Price.beta ≤ (A.positions:ℝ)^Price.beta :=
    power_positions (by omega)
  exact (heC i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity)))

end SuperlinearMcsp.RegularNetwork.Family
