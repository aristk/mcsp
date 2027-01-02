/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.CompleteRound

/-!
# Repeated compression with geometric energy decay

The degree and the largest number of index bits lost per round are fixed
before the original graph and its input are specified.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger
variable {H v : ℕ}

variable {J : ℕ}

theorem iterate_width (f : FirstScale.Fixed H) (s m J : ℕ) :
    D H ^ 33 * ((D H ^ 34)^s * (m + J)) + J ≤
      (D H ^ 34)^(s+1) * (m + J) := by
  let x := (D H ^ 34)^s * (m + J)
  have h := D_pos H
  have hx : J ≤ x :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hj : J ≤ D H ^ 33 * x := hx.trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc
    _ ≤ D H ^ 33 * x + D H ^ 33 * x := Nat.add_le_add_left hj _
    _ = 2 * (D H ^ 33 * x) := (two_mul _).symm
    _ ≤ D H * (D H ^ 33 * x) := Nat.mul_le_mul_right _ (D_large f)
    _ = _ := by
      change D H * (D H ^ 33 * ((D H ^ 34)^s * (m + J))) = _
      rw [← Nat.mul_assoc, ← pow_succ', ← Nat.mul_assoc, ← pow_succ']

def declining (H J s P : ℕ) (b : ℝ) :=
  (1/4:ℝ)^s * b + 2 * roundLoss H J * (P:ℝ)^Price.beta

theorem declining_nonneg (H J s P : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ declining H J s P b := by
  have := roundLoss_nonneg H J
  unfold declining
  positivity

theorem declining_succ (H J s : ℕ) {a P : ℕ} (ha : a ≤ P) (b : ℝ) :
    declining H J s P b / 4 + roundLoss H J * (a:ℝ)^Price.beta ≤
      declining H J (s+1) P b := by
  have hh : (a:ℝ)^Price.beta ≤ (P:ℝ)^Price.beta :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha) (by linarith [Price.parameters.1])
  have hk := roundLoss_nonneg H J
  have hp := mul_le_mul_of_nonneg_left hh hk
  unfold declining
  rw [pow_succ]
  linarith only [hp,mul_nonneg hk (Real.rpow_nonneg (Nat.cast_nonneg P) Price.beta)]

variable [Fintype V] [Fintype E] [CommSemiring R]

theorem iterate (f : FirstScale.Fixed H) (hR : Restores R H J)
    (A : Family R V E p (baseDegree H)) (s : ℕ)
    (h : p = g + FirstScale.consumed H * s) (hg : 0 < g)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol R v)
    {m : ℕ} {b : ℝ} (hb₀ : 0 ≤ b) (hm : A.Bound m) (hb : A.EnergyBound b) :
    ∃ (V' F : Type) (_ : Fintype V') (_ : Fintype F) (B : Family R V' F g (baseDegree H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ^ s ∧
      B.positions * 2^(bundle H * s) = A.positions ∧ B.Open ∧
      B.Bound ((D H ^ 34)^s * (m + J)) ∧ B.EnergyBound (declining H J s A.positions b) := by
  induction s generalizing g with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at h
    subst g
    obtain ⟨r,hr⟩ := mask_exists hg
    simp only [declining,Nat.mul_zero,pow_zero,one_mul,mul_one]
    refine ⟨V,E,_,_,A.absorb r,A.absorb_value r,le_rfl,rfl,A.absorb_open hr,
      A.absorb_bound r (fun i e ↦ (hm i e).trans (Nat.le_add_right _ _)),
      A.absorb_energy r (fun i ↦ (hb i).trans (le_add_of_nonneg_right ?_))⟩
    have := roundLoss_nonneg H J
    positivity
  | succ s ih =>
    rw [Nat.mul_succ] at h
    have hu : p = g + FirstScale.consumed H + FirstScale.consumed H * s := by omega
    obtain ⟨V',E',vi,ei,B,hB,hcB,hpB,_,hwB,heB⟩ := ih hu (by omega)
    have hpos : B.positions ≤ A.positions := hpB ▸ Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨F,fi,C,hC,hcC,hpC,hoC,hwC,heC⟩ := one_round f hR B rfl hg hv hv' protocol
      (declining_nonneg _ _ _ _ hb₀) hwB heB
    refine ⟨_,_,_,_,C,hC.trans hB,?_,?_,hoC,
      fun i e ↦ (hwC i e).trans (iterate_width f s m J),
      fun i ↦ (heC i).trans (declining_succ H J s hpos b)⟩
    · rw [pow_succ,← Nat.mul_assoc]
      exact hcC.trans (Nat.mul_le_mul_right _ hcB)
    · rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(bundle H*s)),← Nat.mul_assoc,hpC,hpB]

end SuperlinearMcsp.RegularNetwork.Family
