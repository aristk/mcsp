/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Dense
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset

/-!
# Hamming error in the inner circuit and binary entropy binomial tail bound (§2.2, Appendix A.2)
-/

namespace SuperlinearMcsp.AppB

open scoped Classical

noncomputable section

/-- Binary entropy $H_2(\tau) = -\tau \log_2 \tau - (1-\tau) \log_2 (1-\tau)$ expressed using
natural logarithms. -/
def binEnt (τ : ℝ) : ℝ :=
  (-τ * Real.log τ - (1 - τ) * Real.log (1 - τ)) / Real.log 2

/-- Hamming distance between two truth tables on `n` Boolean inputs. -/
def hammingDist {n : ℕ} (x y : Research.B2.Table n) : ℕ :=
  (Finset.univ.filter fun i : Fin n → Bool ↦ x i ≠ y i).card

/-- Hamming ball of radius `r` around a truth table `x`. -/
def hammingBall {n : ℕ} (x : Research.B2.Table n) (r : ℕ) : Finset (Research.B2.Table n) :=
  Finset.univ.filter fun y ↦ hammingDist x y ≤ r

/-- Set of truth tables within Hamming distance `r` of some table with MCSP complexity at most `b`. -/
def approxSmallTables (n b r : ℕ) : Finset (Research.B2.Table n) :=
  (Tables.smallTables n b).biUnion fun x ↦ hammingBall x r

theorem binomial_tail_le_binEnt {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1 / 2) (N : ℕ) :
    ((∑ j ∈ Finset.range (⌊τ * N⌋₊ + 1), Nat.choose N j : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (binEnt τ * N) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1τ : 0 < 1 - τ := by linarith
  have hpow_eq :
      (2 : ℝ) ^ (-(binEnt τ * (N : ℝ))) =
        τ ^ (τ * (N : ℝ)) * (1 - τ) ^ ((1 - τ) * (N : ℝ)) := by
    rw [Real.rpow_def_of_pos h2, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos h1τ,
      ← Real.exp_add]
    congr 1
    rw [binEnt]
    field_simp [hlog2]
    ring
  have hτN : 0 ≤ τ * (N : ℝ) := mul_nonneg h0.le (Nat.cast_nonneg N)
  have hfloor_le_real : (⌊τ * (N : ℝ)⌋₊ : ℝ) ≤ τ * (N : ℝ) := Nat.floor_le hτN
  have hfloor_le_N : ⌊τ * (N : ℝ)⌋₊ ≤ N :=
    Nat.cast_le.mp (hfloor_le_real.trans (mul_le_of_le_one_left (Nat.cast_nonneg N) (by linarith)))
  have hterm : ∀ j ∈ Finset.range (⌊τ * (N : ℝ)⌋₊ + 1),
      (Nat.choose N j : ℝ) * (2 : ℝ) ^ (-(binEnt τ * (N : ℝ))) ≤
        (Nat.choose N j : ℝ) * (τ ^ j * (1 - τ) ^ (N - j)) := by
    intro j hj
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [hpow_eq]
    have hj_le : j ≤ ⌊τ * (N : ℝ)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_le_N : j ≤ N := hj_le.trans hfloor_le_N
    have hj_le_real : (j : ℝ) ≤ τ * (N : ℝ) := (Nat.cast_le.mpr hj_le).trans hfloor_le_real
    have hratio_le_one : τ / (1 - τ) ≤ 1 := by
      rw [div_le_one h1τ]
      linarith
    have hratio_pow : (τ / (1 - τ)) ^ (τ * (N : ℝ)) ≤ (τ / (1 - τ)) ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos h0 h1τ) hratio_le_one hj_le_real
    have h1τN_pos : 0 < (1 - τ) ^ (N : ℝ) := Real.rpow_pos_of_pos h1τ (N : ℝ)
    have hmul := mul_le_mul_of_nonneg_right hratio_pow h1τN_pos.le
    rw [Real.div_rpow h0.le h1τ.le, Real.div_rpow h0.le h1τ.le] at hmul
    have hlhs :
        τ ^ (τ * (N : ℝ)) / (1 - τ) ^ (τ * (N : ℝ)) * (1 - τ) ^ (N : ℝ) =
          τ ^ (τ * (N : ℝ)) * (1 - τ) ^ ((1 - τ) * (N : ℝ)) := by
      have hsplit : (N : ℝ) = τ * (N : ℝ) + (1 - τ) * (N : ℝ) := by ring
      have hpow_split :
          (1 - τ) ^ (N : ℝ) = (1 - τ) ^ (τ * (N : ℝ)) * (1 - τ) ^ ((1 - τ) * (N : ℝ)) := by
        conv_lhs => rw [hsplit]
        exact Real.rpow_add h1τ (τ * (N : ℝ)) ((1 - τ) * (N : ℝ))
      have hne : (1 - τ) ^ (τ * (N : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos h1τ _).ne'
      rw [hpow_split]
      field_simp [hne]
    have hrhs :
        τ ^ (j : ℝ) / (1 - τ) ^ (j : ℝ) * (1 - τ) ^ (N : ℝ) =
          τ ^ j * (1 - τ) ^ (N - j) := by
      have hsub : (1 - τ) ^ ((N : ℝ) - (j : ℝ)) = (1 - τ) ^ (N : ℝ) / (1 - τ) ^ (j : ℝ) :=
        Real.rpow_sub h1τ (N : ℝ) (j : ℝ)
      rw [← Real.rpow_natCast τ j, ← Real.rpow_natCast (1 - τ) (N - j),
        Nat.cast_sub hj_le_N, hsub]
      ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hsum_le :
      ((∑ j ∈ Finset.range (⌊τ * (N : ℝ)⌋₊ + 1), Nat.choose N j : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(binEnt τ * (N : ℝ))) ≤ 1 := by
    calc
      ((∑ j ∈ Finset.range (⌊τ * (N : ℝ)⌋₊ + 1), Nat.choose N j : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(binEnt τ * (N : ℝ)))
          = ∑ j ∈ Finset.range (⌊τ * (N : ℝ)⌋₊ + 1),
              (Nat.choose N j : ℝ) * (2 : ℝ) ^ (-(binEnt τ * (N : ℝ))) := by
            push_cast
            rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ Finset.range (⌊τ * (N : ℝ)⌋₊ + 1),
            (Nat.choose N j : ℝ) * (τ ^ j * (1 - τ) ^ (N - j)) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.range (N + 1),
            (Nat.choose N j : ℝ) * (τ ^ j * (1 - τ) ^ (N - j)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.range_mono (Nat.add_le_add_right hfloor_le_N 1)
          · intro j _ _
            positivity
      _ = (τ + (1 - τ)) ^ N := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = 1 := by
          have : τ + (1 - τ) = 1 := by ring
          rw [this, one_pow]
  have hpos : 0 < (2 : ℝ) ^ (binEnt τ * (N : ℝ)) := Real.rpow_pos_of_pos h2 _
  have hfinal := mul_le_mul_of_nonneg_right hsum_le hpos.le
  rw [mul_assoc, ← Real.rpow_add h2, neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hfinal
  exact hfinal

theorem hammingBall_card {n : ℕ} (x : Research.B2.Table n) (r : ℕ) :
    (hammingBall x r).card = ∑ j ∈ Finset.range (r + 1), Nat.choose (2 ^ n) j := by
  let T : Finset (Finset (Fin n → Bool)) :=
    (Finset.range (r + 1)).biUnion fun j ↦ (Finset.univ : Finset (Fin n → Bool)).powersetCard j
  let diff : Research.B2.Table n → Finset (Fin n → Bool) :=
    fun y ↦ Finset.univ.filter fun p : Fin n → Bool ↦ x p ≠ y p
  let flip : Finset (Fin n → Bool) → Research.B2.Table n :=
    fun S p ↦ if p ∈ S then !x p else x p
  have hbij : (hammingBall x r).card = T.card := by
    refine Finset.card_nbij' diff flip ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, hammingBall, Finset.mem_filter] at hy
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(diff y).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hy.2), ?_⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_biUnion] at hS
      rcases hS with ⟨k, hk, hSk⟩
      rw [Finset.mem_powersetCard] at hSk
      rw [Finset.mem_coe, hammingBall, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hdiff_eq : diff (flip S) = S := by
        ext p
        by_cases hp : p ∈ S <;> cases hx : x p <;> simp [diff, flip, hp]
      rw [hammingDist, show (Finset.univ.filter fun i : Fin n → Bool ↦ x i ≠ flip S i) = diff (flip S) from rfl,
        hdiff_eq, hSk.2]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    · intro y _
      ext p
      cases hx : x p <;> cases hy : y p <;> simp [diff, flip, hx, hy]
    · intro S _
      ext p
      by_cases hp : p ∈ S <;> cases hx : x p <;> simp [diff, flip, hp]
  have hdisj : ((Finset.range (r + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k ↦ (Finset.univ : Finset (Fin n → Bool)).powersetCard k) := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSa hSb
    rw [Finset.mem_powersetCard] at hSa hSb
    exact hab (hSa.2.symm.trans hSb.2)
  rw [hbij, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

theorem hammingBall_card_le_binEnt {n : ℕ} (x : Research.B2.Table n)
    {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1 / 2) :
    ((hammingBall x ⌊τ * (2 ^ n : ℕ)⌋₊).card : ℝ) ≤ (2 : ℝ) ^ (binEnt τ * 2 ^ n) := by
  rw [hammingBall_card]
  simpa using binomial_tail_le_binEnt h0 h1 (2 ^ n)

theorem approxSmallTables_card_le (n b r : ℕ) :
    (approxSmallTables n b r).card ≤
      (Tables.smallTables n b).card * ∑ j ∈ Finset.range (r + 1), Nat.choose (2 ^ n) j := by
  calc
    (approxSmallTables n b r).card
        ≤ ∑ x ∈ Tables.smallTables n b, (hammingBall x r).card := Finset.card_biUnion_le
    _ = ∑ _x ∈ Tables.smallTables n b, ∑ j ∈ Finset.range (r + 1), Nat.choose (2 ^ n) j := by
        refine Finset.sum_congr rfl fun x _ ↦ hammingBall_card x r
    _ = (Tables.smallTables n b).card * ∑ j ∈ Finset.range (r + 1), Nat.choose (2 ^ n) j := by
        rw [Finset.sum_const, smul_eq_mul]

theorem mem_approxSmallTables {n b r : ℕ} {y : Research.B2.Table n} :
    y ∈ approxSmallTables n b r ↔ ∃ x, Research.B2.MCSP x b ∧ hammingDist x y ≤ r := by
  simp [approxSmallTables, hammingBall, Tables.smallTables]

end

end SuperlinearMcsp.AppB
