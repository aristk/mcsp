/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LabelRound

/-!
# Iterating the local programs, including all external and private fields
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d k m v b s l a T H J K : ℕ}

open Trigger

def labelBudget (H K b n s : ℕ) :=
  D H ^ s * (n + LoopRules.length (baseDegree H) b + s * (fixedCharge H K * (b+1)))

theorem budget_succ (H K b n s : ℕ) :
    D H * labelBudget H K b n s + fixedCharge H K * (b+1) ≤ labelBudget H K b n (s+1) := by
  unfold labelBudget
  rw [Nat.succ_mul,← Nat.add_assoc,Nat.mul_add (D H ^ (s+1))]
  rw [pow_succ',Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.mul_pos (D_pos H) (pow_pos (D_pos H) s))) _

variable [Fintype V] [Fintype E]

theorem iterate_labeled (f : FirstScale.Fixed H) (hR : CodedRestore m H J K)
    (A : Family (Inputs m) V E p (baseDegree H)) (s : ℕ)
    (h : p = g + FirstScale.consumed H * s) (hg : 0 < g)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod m) v)
    {e : ℝ} (he : 0 ≤ e) (hl : A.Bound l) (hb : A.EnergyBound e) (hr : A.Labels n a T)
    (hw : (D H ^ 34)^s * (l + J) < 2 ^ b) (ha : D H ^ s * a < 2 ^ b) :
    ∃ (V' F : Type) (_ : Fintype V') (_ : Fintype F) (B : Family (Inputs m) V' F g (baseDegree H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ^ s ∧
      B.positions * 2^(bundle H * s) = A.positions ∧ B.Open ∧
      B.Bound ((D H ^ 34)^s * (l + J)) ∧ B.EnergyBound (declining H J s A.positions e) ∧
      B.Labels (labelBudget H K b n s) (D H ^ s * a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  induction s generalizing g with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at h
    subst g
    obtain ⟨r,hrr⟩ := mask_exists hg
    simp only [declining,Nat.mul_zero,pow_zero,one_mul,mul_one,labelBudget,zero_mul,add_zero] at hw ⊢
    have hw₀ : l < 2 ^ b := lt_of_le_of_lt (Nat.le_add_right _ J) hw
    refine ⟨V,E,_,_,A.absorb r,A.absorb_value r,le_rfl,rfl,A.absorb_open hrr,
      A.absorb_bound r (fun i j ↦ (hl i j).trans (Nat.le_add_right _ _)),
      A.absorb_energy r (fun i ↦ (hb i).trans (le_add_of_nonneg_right ?_)),
      hr.absorb r (fun i j ↦ lt_of_le_of_lt (hl i j) hw₀),Extends.refl _ _⟩
    have := roundLoss_nonneg H J
    positivity
  | succ s ih =>
    rw [Nat.mul_succ] at h
    have hu : p = g + FirstScale.consumed H + FirstScale.consumed H * s := by omega
    have hw₀ := lt_of_le_of_lt (iterate_width f s l J) hw
    have hw' : (D H ^ 34)^s * (l+J) < 2 ^ b :=
      lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ (pow_pos (D_pos H) 33)).trans
        (Nat.le_add_right _ _)) hw₀
    rw [pow_succ',Nat.mul_assoc] at ha
    obtain ⟨V',E',vi,ei,B,hB,hcB,hpB,_,hwB,heB,hrB,htB⟩ := ih hu (by omega) hw'
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (D_pos H)) ha)
    have hpos : B.positions ≤ A.positions := hpB ▸ Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨F,fi,C,hC,hcC,hpC,hoC,hwC,heC,hrC,htC⟩ := round_labeled f hR B rfl hg hv hv' P
      (declining_nonneg _ _ _ _ he) hwB heB hrB hw₀ ha
    refine ⟨_,_,_,_,C,hC.trans hB,?_,?_,hoC,
      fun i j ↦ (hwC i j).trans (iterate_width f s l J),
      fun i ↦ (heC i).trans (declining_succ H J s hpos e),?_,htC.trans htB⟩
    · rw [pow_succ,← Nat.mul_assoc]
      exact hcC.trans (Nat.mul_le_mul_right _ hcB)
    · rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(bundle H*s)),← Nat.mul_assoc,hpC,hpB]
    · exact hrC.mono (budget_succ _ _ _ _ _) (by rw [pow_succ',Nat.mul_assoc]) le_rfl

end SuperlinearMcsp.RegularNetwork.Family
