/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GroupScale

/-!
# An arbitrary number of grouping steps

Both the maximum field width and the number of layouts increase by
at most the ratio of the final and initial degrees. The energy estimate
holds separately for each summand, with one common additive constant.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger

def loss (t : ℕ) : ℕ → ℝ
  | 0 => 0
  | r+1 => Price.rho * loss t r + addition (2^degreeBits t r)

theorem loss_nonneg (t r : ℕ) : 0 ≤ loss t r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact add_nonneg (mul_nonneg rho_nonneg ih) (addition_nonneg _)

theorem degree_ge (ht : 2 ≤ t) (r : ℕ) : 2 ≤ degreeBits t r := by
  cases r
  · exact ht
  · rw [degreeBits]; omega

theorem positions_le [Fintype V] (hp : g ≤ p) :
    Fintype.card (Group g V) ≤ Fintype.card (Group p V) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hp)

theorem step_energy_bound {b : ℝ} {a P : ℕ} (ha : a ≤ P) (r : ℕ) :
    Price.rho * (Price.rho ^ r * b + loss t r * (P:ℝ)^Price.beta) +
      addition (2^degreeBits t r) * (a:ℝ)^Price.beta ≤
      Price.rho^(r+1) * b + loss t (r+1) * (P:ℝ)^Price.beta := by
  have hh : (a:ℝ)^Price.beta ≤ (P:ℝ)^Price.beta :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha) (by linarith [Price.parameters.1])
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (addition_nonneg _))).trans_eq ?_
  rw [loss,pow_succ]
  ring

variable [Fintype V] [Fintype E] [CommSemiring R] {v : ℕ}

theorem groups (A : Family R V E p (2^t)) (r : ℕ) (h : p = g + groupedBits t r) (hg : 0 < g)
    (ht : 2 ≤ t) (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol R v)
    {m : ℕ} {b : ℝ} (hm : A.Bound m) (hb : A.EnergyBound b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family R V F g (2^degreeBits t r)),
      B.value = A.value ∧ B.count ≤ A.count * 2^groupedBits t r ∧
      B.Bound (2^groupedBits t r * m) ∧ B.Open ∧
      B.EnergyBound (Price.rho ^ r * b + loss t r * (A.positions:ℝ)^Price.beta) := by
  induction r generalizing g with
  | zero =>
    simp only [groupedBits,add_zero] at h
    subst g
    obtain ⟨s,hs⟩ := mask_exists hg
    simp only [degreeBits,groupedBits,loss,pow_zero,one_mul,mul_one,zero_mul,add_zero]
    exact ⟨E,_,A.absorb s,A.absorb_value s,le_rfl,A.absorb_bound s hm,
      A.absorb_open hs,A.absorb_energy s hb⟩
  | succ r ih =>
    let k := groupBits (degreeBits t r)
    have hc : groupedBits t (r+1) = groupedBits t r + k := rfl
    have hu : p = g+k+groupedBits t r := by rw [hc] at h; omega
    obtain ⟨F,fi,B,hB,hcB,hwB,_,heB⟩ := ih hu (by omega)
    obtain ⟨C,hC,hcC,hwC,hoC,heC⟩ := one_group B (g := g) rfl hg (degree_ge ht r)
      hv hv' protocol hwB heB
    rw [degreeBits,hc,pow_add (2 : ℕ) (groupedBits t r) k]
    refine ⟨_,_,C,hC.trans hB,?_,?_,hoC,?_⟩
    · exact hcC.trans ((Nat.mul_le_mul_right _ hcB).trans_eq (Nat.mul_assoc _ _ _))
    · rw [Nat.mul_comm (2^groupedBits t r), Nat.mul_assoc]
      exact hwC
    · have hpos : B.positions ≤ A.positions := positions_le (by omega)
      exact fun i ↦ (heC i).trans (step_energy_bound hpos r)

end SuperlinearMcsp.RegularNetwork.Family
