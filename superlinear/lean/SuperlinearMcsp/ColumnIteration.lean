/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnRound

/-!
# Direct dependence on choices after an arbitrary number of rounds
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose LocalChart
open Family WordRead GraphPackets DegreeCodedRestore Trigger
open scoped Classical

variable {V E F S X : Type} {p q g t n d m s v b y M l a T r H J : ℕ}
  [Fintype V] [Fintype E] {R : Budget}

def budgetAfter (H m s : ℕ) := (D H ^ 128)^s * loopCost (baseDegree H) m

theorem budgetAfter_le (H m s : ℕ) : m ≤ budgetAfter H m s :=
  le_trans (show m ≤ loopCost (baseDegree H) m by unfold loopCost;omega)
    (Nat.le_mul_of_pos_left _ (pow_pos (pow_pos (D_pos H) _) _))

theorem iterate (f : FirstScale.Fixed H) (hR : RestorationBudget H (routeAdditive f) J)
    (A : Family (Inputs 2) V E p (baseDegree H)) (s : ℕ)
    (h : p = g + FirstScale.consumed H * s) (hg : 0 < g)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod 2) v)
    {e : ℝ} (he : 0 ≤ e) (hl : A.Bound l) (hb : A.EnergyBound e) (hr : Supported R A m n a T)
    (hw : (D H ^ 34)^s * (l + J) < 2 ^ b) (ha : D H ^ s * a < 2 ^ b)
    (hu' : R.high ≤ g) (hN : A.positions * baseDegree H ≤ R.columns*2^R.high)
    (hlimit : 2^b ≤ R.width) (hm : p ≤ m) (hm' : reserve f ≤ m) :
    ∃ (V' F : Type) (_ : Fintype V') (_ : Fintype F) (B : Family (Inputs 2) V' F g (baseDegree H)),
      B.value = A.value ∧ B.count ≤ A.count * D H ^ s ∧
      B.positions * 2^(bundle H * s) = A.positions ∧ B.Open ∧
      B.Bound ((D H ^ 34)^s * (l + J)) ∧ B.EnergyBound (declining H J s A.positions e) ∧
      Supported R B (budgetAfter H m s) (labelBudget H (restoreK H) b n s) (D H ^ s * a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  induction s generalizing g with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at h
    subst g
    obtain ⟨r,hrr⟩ := mask_exists hg
    simp only [declining,Nat.mul_zero,pow_zero,one_mul,mul_one,labelBudget,budgetAfter,zero_mul,add_zero] at hw ⊢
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
      (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (D_pos H)) ha) (by omega)
    have hpos : B.positions ≤ A.positions := hpB ▸ Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    obtain ⟨F,fi,C,hC,hcC,hpC,hoC,hwC,heC,hrC,htC⟩ := round f hR B rfl hg hv hv' P
      (declining_nonneg _ _ _ _ he) hwB heB hrB hw₀ ha hu'
      ((Nat.mul_le_mul_right _ hpos).trans hN) hlimit
      (le_trans (by omega : g + FirstScale.consumed H ≤ m) (budgetAfter_le H m s))
      (hm'.trans (budgetAfter_le H m s))
    refine ⟨_,_,_,_,C,hC.trans hB,?_,?_,hoC,
      fun i j ↦ (hwC i j).trans (iterate_width f s l J),
      fun i ↦ (heC i).trans (declining_succ H J s hpos e),?_,htC.trans htB⟩
    · rw [pow_succ,← Nat.mul_assoc]
      exact hcC.trans (Nat.mul_le_mul_right _ hcB)
    · rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(bundle H*s)),← Nat.mul_assoc,hpC,hpB]
    · exact hrC.mono (by unfold budgetAfter;rw [pow_succ' (D H^128) s,Nat.mul_assoc])
        (budget_succ _ _ _ _ _) (by rw [pow_succ',Nat.mul_assoc]) le_rfl

end SuperlinearMcsp.Column
