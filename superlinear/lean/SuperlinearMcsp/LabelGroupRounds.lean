/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LabelGroupScale

/-!
# Composing the short descriptions through all groupings of a round
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d D k m v b s l a T : ℕ}

open Trigger

theorem charges_succ (t r s b : ℕ) :
    2^groupBits (degreeBits t r) * (2^groupedBits t r * s + extra t r * (b+1)) +
      expense (2^degreeBits t r) 1 * (b+1) =
      2^groupedBits t (r+1)*s + extra t (r+1)*(b+1) := by
  rw [extra,show groupedBits t (r+1) = groupedBits t r + groupBits (degreeBits t r) from rfl,
    pow_add (2:ℕ) (groupedBits t r)]
  ring

variable [Fintype V] [Fintype E]

theorem many_labeled (A : Family (Inputs m) V E p (2^t)) (r : ℕ)
    (h : p = g + groupedBits t r) (hg : 0 < g) (ht : 2 ≤ t)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod m) v)
    {e : ℝ} (hl : A.Bound l) (hb : A.EnergyBound e) (hr : A.Labels s a T)
    (hw : 2 ^ groupedBits t r * l < 2 ^ b) (ha : 2 ^ groupedBits t r * a < 2 ^ b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family (Inputs m) V F g (2^degreeBits t r)),
      B.value = A.value ∧ B.count ≤ A.count * 2^groupedBits t r ∧
      B.Bound (2^groupedBits t r * l) ∧ B.Open ∧
      B.EnergyBound (Price.rho ^ r * e + loss t r * (A.positions:ℝ)^Price.beta) ∧
      B.Labels (2^groupedBits t r*s + extra t r * (b+1)) (2^groupedBits t r*a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  induction r generalizing g with
  | zero =>
    simp only [groupedBits,add_zero] at h
    subst g
    obtain ⟨z,hz⟩ := mask_exists hg
    simp only [degreeBits,groupedBits,loss,pow_zero,one_mul,mul_one,zero_mul,add_zero,extra] at hw ⊢
    exact ⟨E,_,A.absorb z,A.absorb_value z,le_rfl,A.absorb_bound z hl,
      A.absorb_open hz,A.absorb_energy z hb,
      (hr.absorb z (b := b) (fun i j ↦ lt_of_le_of_lt (hl i j) hw)).mono
        (Nat.add_le_add_left (loop_charge _ _) _) le_rfl le_rfl, Extends.refl _ _⟩
  | succ r ih =>
    let k := groupBits (degreeBits t r)
    have hc : groupedBits t (r+1) = groupedBits t r + k := rfl
    have hu : p = g+k+groupedBits t r := by rw [hc] at h; omega
    have he : 2^groupedBits t (r+1) = 2^k * 2^groupedBits t r := by
      rw [hc,pow_add,Nat.mul_comm]
    rw [he,Nat.mul_assoc] at hw ha
    obtain ⟨F,fi,B,hB,hcB,hwB,_,heB,hrB,htB⟩ := ih hu (by omega)
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)) hw)
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)) ha)
    obtain ⟨C,hC,hcC,hwC,hoC,heC,hrC,htC⟩ := one_labeled B (g := g) rfl hg (degree_ge ht r)
      hv hv' P hwB heB hrB hw ha
    rw [degreeBits]
    refine ⟨_,_,C,hC.trans hB,?_,?_,hoC,?_,?_,htC.trans htB⟩
    · rw [hc,pow_add (2:ℕ) (groupedBits t r) k]
      exact hcC.trans ((Nat.mul_le_mul_right _ hcB).trans_eq (Nat.mul_assoc _ _ _))
    · rw [he,Nat.mul_assoc]; exact hwC
    · have hpos : B.positions ≤ A.positions := positions_le (by omega)
      exact fun i ↦ (heC i).trans (step_energy_bound hpos r)
    · rw [charges_succ] at hrC
      exact hrC.mono le_rfl (by rw [he,Nat.mul_assoc]) le_rfl

end SuperlinearMcsp.RegularNetwork.Family
