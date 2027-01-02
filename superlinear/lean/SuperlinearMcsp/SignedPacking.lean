/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SuperlinearMcsp.SignedWire

/-!
# Signed block packing

Products of signed two-wire identities split into high- and low-positive-count
terms. The two placements can then be selected term by term without duplicating
the value.
-/

open scoped BigOperators

namespace SuperlinearMcsp.SignedPacking

variable {R : Type*} [CommRing R]

private def blockTerm {t : Nat} (P Q : Fin t → R) (J : Finset (Fin t)) : R :=
  (∏ i ∈ J, P i) * ∏ i ∈ (Finset.univ : Finset (Fin t)) \ J, Q i

/-- Terms with at least `4t/5` positive factors. -/
def Phi {t : Nat} (P Q : Fin t → R) : R :=
  ∑ J ∈ (Finset.univ : Finset (Fin t)).powerset,
    if 4 * t ≤ 5 * J.card then blockTerm P Q J else 0

/-- Terms with fewer than `4t/5` positive factors. -/
def Psi {t : Nat} (P Q : Fin t → R) : R :=
  ∑ J ∈ (Finset.univ : Finset (Fin t)).powerset,
    if 4 * t ≤ 5 * J.card then 0 else blockTerm P Q J

/-- The high and low terms together are the exact expansion of the block product. -/
theorem phi_add_psi_eq_product {t : Nat} (P Q : Fin t → R) :
    Phi P Q + Psi P Q = ∏ i, (P i + Q i) := by
  classical
  have hsplit : Phi P Q + Psi P Q =
      ∑ J ∈ (Finset.univ : Finset (Fin t)).powerset, blockTerm P Q J := by
    unfold Phi Psi
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro J hJ
    by_cases h : 4 * t ≤ 5 * J.card <;> simp [h]
  calc
    Phi P Q + Psi P Q =
        ∑ J ∈ (Finset.univ : Finset (Fin t)).powerset, blockTerm P Q J := hsplit
    _ = ∏ i ∈ (Finset.univ : Finset (Fin t)), (P i + Q i) := by
      symm
      simpa [blockTerm] using
        (Finset.prod_add P Q (Finset.univ : Finset (Fin t)))

/-- The split expansion applied to the two signs from `SignedWire` on each block. -/
theorem signedWire_block_expansion {α : Type*} [LinearOrder α] [DecidableEq α]
    {t : Nat} (x z : Fin t → α) (S T : Fin t → Finset α) :
    Phi (fun i ↦ SuperlinearMcsp.SignedWire.positiveTerm (R := R) (x i) (z i) (S i) (T i))
        (fun i ↦ SuperlinearMcsp.SignedWire.negativeTerm (R := R) (x i) (z i) (S i) (T i)) +
      Psi (fun i ↦ SuperlinearMcsp.SignedWire.positiveTerm (R := R) (x i) (z i) (S i) (T i))
        (fun i ↦ SuperlinearMcsp.SignedWire.negativeTerm (R := R) (x i) (z i) (S i) (T i)) =
      ∏ i, SuperlinearMcsp.SignedWire.indicator (R := R) (x i) (z i) (S i) (T i) := by
  classical
  rw [phi_add_psi_eq_product]
  apply Finset.prod_congr rfl
  intro i hi
  exact (SuperlinearMcsp.SignedWire.signed_two_wire_identity (R := R) (x i) (z i) (S i) (T i)).symm

/-- The three stay widths in the high-positive-count row total to `a+b-t`. -/
theorem phi_stay_width_sum (a b t : Nat) (ha : 24 * t ≤ a) (hb : t ≤ b) :
    (a - 24 * t) + (b - t) + 24 * t = a + b - t := by omega

/-- The move width in the low-positive-count row saves exactly `t` bits. -/
theorem psi_move_width (a b t : Nat) (ht : t ≤ a + b) :
    a + b - t + t = a + b := by omega

/-- Across the four table entries, the two favorable placements each save `t`. -/
theorem four_placement_width_totals (a b t : Nat)
    (ha : 24 * t ≤ a) (hb : t ≤ b) (ht : t ≤ a + b) :
    (a - 24 * t + (b - t) + 24 * t) + (a + b - t) + 2 * t =
      (a + b) + (a + b) := by omega

/-- A quotient block count fits the first wire and the second wire. -/
theorem block_count_fits (a b v t : Nat) (hv : 24 ≤ v)
    (ht : t = min a b / v) : 24 * t ≤ a ∧ t ≤ b := by
  subst t
  refine ⟨?_, ?_⟩
  · have hdiv : min a b / v * v ≤ min a b := Nat.div_mul_le_self _ _
    calc
      24 * (min a b / v) = (min a b / v) * 24 := Nat.mul_comm _ _
      _ ≤ (min a b / v) * v := Nat.mul_le_mul_left _ hv
      _ ≤ min a b := hdiv
      _ ≤ a := Nat.min_le_left _ _
  · exact (Nat.div_le_self _ _).trans (Nat.min_le_right _ _)

/-- Choosing the cheaper of two placements never exceeds their average cost. -/
theorem min_cost_le_average {K : Type*} [Fintype K] (stay move : K → Nat) :
    2 * (∑ k, min (stay k) (move k)) ≤ (∑ k, stay k) + ∑ k, move k := by
  classical
  have hpoint (k : K) : 2 * min (stay k) (move k) ≤ stay k + move k := by omega
  calc
    2 * (∑ k, min (stay k) (move k)) = ∑ k, 2 * min (stay k) (move k) := by
      rw [← Finset.mul_sum]
    _ ≤ ∑ k, (stay k + move k) :=
      Finset.sum_le_sum (fun k hk ↦ hpoint k)
    _ = (∑ k, stay k) + ∑ k, move k := by rw [Finset.sum_add_distrib]

/-- Deterministic tie-breaking chooses stay whenever its cost is no larger. -/
def chooseStay (stay move : Nat) : Bool := decide (stay ≤ move)

theorem chosen_cost_eq_min (stay move : Nat) :
    (if chooseStay stay move then stay else move) = min stay move := by
  by_cases h : stay ≤ move
  · simp [chooseStay, h]
  · have hm : move ≤ stay := Nat.le_of_not_ge h
    simp [chooseStay, h, hm]

/-- Choose one realization of each term; when both placements agree, the sum is unchanged. -/
def selectedPlacementSum {K : Type*} [Fintype K] (stay move : K → R)
    (stayCost moveCost : K → Nat) : R :=
  ∑ k, if chooseStay (stayCost k) (moveCost k) then stay k else move k

theorem selectedPlacementSum_eq {K : Type*} [Fintype K] (stay move : K → R)
    (stayCost moveCost : K → Nat) (hAgree : ∀ k, stay k = move k) :
    selectedPlacementSum stay move stayCost moveCost = ∑ k, stay k := by
  classical
  unfold selectedPlacementSum
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : stayCost k ≤ moveCost k <;> simp [chooseStay, h, hAgree k]

/-- The selected realization costs exactly the cheaper of the two placements per term. -/
def selectedPlacementCost {K : Type*} [Fintype K] (stayCost moveCost : K → Nat) : Nat :=
  ∑ k, if chooseStay (stayCost k) (moveCost k) then stayCost k else moveCost k

theorem selectedPlacementCost_eq_min {K : Type*} [Fintype K]
    (stayCost moveCost : K → Nat) :
    selectedPlacementCost stayCost moveCost = ∑ k, min (stayCost k) (moveCost k) := by
  simp [selectedPlacementCost, chosen_cost_eq_min]

theorem selectedPlacementCost_le_average {K : Type*} [Fintype K]
    (stayCost moveCost : K → Nat) :
    2 * selectedPlacementCost stayCost moveCost ≤
      (∑ k, stayCost k) + ∑ k, moveCost k := by
  rw [selectedPlacementCost_eq_min]
  exact min_cost_le_average stayCost moveCost

def blockSetWidth : Nat := 2 ^ 12

def blockUniverseWidth : Nat := blockSetWidth ^ 2

/-- Number of bits used to index the first `2^v` sets of the chosen block size. -/
private theorem choose_pred_ratio {n k v : Nat} (hk : 0 < k) (hkn : k ≤ n)
    (hpow : Nat.choose n k < 2 ^ (v + 1)) :
    (Nat.choose n (k - 1) : ℚ) / (2 : ℚ) ^ v <
      (2 * k : ℚ) / ((n - k + 1 : Nat) : ℚ) := by
  have hrec : Nat.choose n k * k = Nat.choose n (k - 1) * (n - k + 1) := by
    have h := Nat.choose_succ_right_eq n (k - 1)
    have hi : k - 1 + 1 = k := by omega
    have hn : n - (k - 1) = n - k + 1 := by omega
    simpa [hi, hn] using h
  have hpowNat : Nat.choose n k < 2 ^ v * 2 := by
    simpa [Nat.pow_succ, Nat.mul_comm] using hpow
  have hrecQ : (Nat.choose n k : ℚ) * k =
      (Nat.choose n (k - 1) : ℚ) * ((n - k + 1 : Nat) : ℚ) := by exact_mod_cast hrec
  have hpowQ : (Nat.choose n k : ℚ) < (2 : ℚ) ^ v * 2 := by exact_mod_cast hpowNat
  have hden : 0 < n - k + 1 := by omega
  rw [div_lt_div_iff₀ (by positivity) (by exact_mod_cast hden)]
  calc
    (Nat.choose n (k - 1) : ℚ) * ((n - k + 1 : Nat) : ℚ) =
        (Nat.choose n k : ℚ) * k := hrecQ.symm
    _ < ((2 : ℚ) ^ v * 2) * k := mul_lt_mul_of_pos_right hpowQ (by positivity)
    _ = (2 * k : ℚ) * (2 : ℚ) ^ v := by ring

private theorem choose_succ_ratio {n k v : Nat} (hk : 0 < k) (hkn : k < n)
    (hpow : Nat.choose n k < 2 ^ (v + 1)) :
    (Nat.choose n (k + 1) : ℚ) / ((n : ℚ) * (2 : ℚ) ^ v) <
      ((2 * (n - k) : Nat) : ℚ) / ((n : ℚ) * (k + 1 : ℚ)) := by
  have hrec := Nat.choose_succ_right_eq n k
  have hrecQ : (Nat.choose n (k + 1) : ℚ) * (k + 1) =
      (Nat.choose n k : ℚ) * ((n - k : Nat) : ℚ) := by exact_mod_cast hrec
  have hpowNat : Nat.choose n k < 2 ^ v * 2 := by
    simpa [Nat.pow_succ, Nat.mul_comm] using hpow
  have hpowQ : (Nat.choose n k : ℚ) < (2 : ℚ) ^ v * 2 := by exact_mod_cast hpowNat
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hkn)
  have hdiffNat : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hdiff : (0 : ℚ) < (n - k : Nat) := by exact_mod_cast hdiffNat
  have hsubQ : ((n - k : Nat) : ℚ) = (n : ℚ) - k := Nat.cast_sub hkn.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    (Nat.choose n (k + 1) : ℚ) * ((n : ℚ) * (k + 1)) =
        ((Nat.choose n (k + 1) : ℚ) * (k + 1)) * n := by ring
    _ = ((Nat.choose n k : ℚ) * ((n - k : Nat) : ℚ)) * n := by rw [hrecQ]
    _ < (((2 : ℚ) ^ v * 2) * ((n - k : Nat) : ℚ)) * n := by
      exact mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_right hpowQ hdiff) hnpos
    _ = ((2 * (n - k) : Nat) : ℚ) * ((n : ℚ) * (2 : ℚ) ^ v) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      rw [hsubQ]
      ring

/-- The floor-log alphabet contains at least its full power-of-two prefix. -/
def alphabetBits (n k : Nat) : Nat := Nat.log 2 (Nat.choose n k)

theorem choose_log_capacity (n k : Nat) (hkn : k ≤ n) :
    2 ^ alphabetBits n k ≤ Nat.choose n k :=
  Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.choose_pos hkn))

theorem choose_log_upper (n k : Nat) :
    Nat.choose n k < 2 ^ (alphabetBits n k + 1) := by
  simpa only [alphabetBits, Nat.succ_eq_add_one] using
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.choose n k)

/-- The deletion estimate at the floor-log alphabet size. -/
theorem choose_pred_ratio_log {n k : Nat} (hk : 0 < k) (hkn : k ≤ n) :
    (Nat.choose n (k - 1) : ℚ) / (2 : ℚ) ^ alphabetBits n k <
      (2 * k : ℚ) / ((n - k + 1 : Nat) : ℚ) :=
  choose_pred_ratio hk hkn (choose_log_upper n k)

/-- The insertion estimate at the floor-log alphabet size. -/
theorem choose_succ_ratio_log {n k : Nat} (hk : 0 < k) (hkn : k < n) :
    (Nat.choose n (k + 1) : ℚ) / ((n : ℚ) * (2 : ℚ) ^ alphabetBits n k) <
      ((2 * (n - k) : Nat) : ℚ) / ((n : ℚ) * (k + 1 : ℚ)) :=
  choose_succ_ratio hk hkn (choose_log_upper n k)

/-- The two numerical ratios after applying the neighboring-binomial identities. -/
theorem block_neighbor_ratios_small :
    (2 * blockSetWidth : ℚ) / ((blockUniverseWidth - blockSetWidth + 1 : Nat) : ℚ) ≤
        (1 : ℚ) / 2 ^ 10 ∧
      ((2 * (blockUniverseWidth - blockSetWidth) : Nat) : ℚ) /
        ((blockUniverseWidth : ℚ) * (blockSetWidth + 1 : ℚ)) ≤ (1 : ℚ) / 2 ^ 10 := by
  constructor <;> norm_num [blockSetWidth, blockUniverseWidth]

end SuperlinearMcsp.SignedPacking
