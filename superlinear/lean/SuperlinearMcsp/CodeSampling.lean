/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CodeRecursive
import SuperlinearMcsp.Walsh
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite sparse parity sampling -/

open scoped BigOperators Classical
open Finset

namespace SuperlinearMcsp.CodeSampling

open SuperlinearMcsp.CodeRecursive


abbrev SampleChoice (n : Nat) := Bool × Fin n

def sampleTerm {n : Nat} (z : Bits n) (c : SampleChoice n) : ZMod 2 :=
  if c.1 then z c.2 else 0

def sampleRow {n d : Nat} (z : Bits n) (s : Fin d → SampleChoice n) : ZMod 2 :=
  ∑ i : Fin d, sampleTerm z (s i)

lemma sampleTerm_add {n : Nat} (x y : Bits n) (c : SampleChoice n) :
    sampleTerm (x + y) c = sampleTerm x c + sampleTerm y c := by
  by_cases hc : c.1 <;> simp [sampleTerm, hc]

lemma sampleRow_add {n d : Nat} (x y : Bits n) (s : Fin d → SampleChoice n) :
    sampleRow (x + y) s = sampleRow x s + sampleRow y s := by
  simp only [sampleRow]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  exact sampleTerm_add x y (s i)

lemma sum_pi_product {α : Type} [Fintype α] (f : α → Int) (n : Nat) :
    (∑ s : Fin n → α, ∏ i : Fin n, f (s i)) = (∑ a : α, f a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
        Fin.consEquiv (fun _ : Fin (n + 1) => α)
      calc
        (∑ s : Fin (n + 1) → α, ∏ i : Fin (n + 1), f (s i)) =
            ∑ p : α × (Fin n → α), ∏ i : Fin (n + 1), f (e p i) :=
              (Equiv.sum_comp e (fun s => ∏ i : Fin (n + 1), f (s i))).symm
        _ = ∑ a : α, ∑ s : Fin n → α, f a * ∏ i : Fin n, f (s i) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro s hs
          simp [e, Fin.consEquiv, Fin.prod_univ_succ]
        _ = (∑ a : α, f a) * (∑ s : Fin n → α, ∏ i : Fin n, f (s i)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a ha
          rw [← Finset.mul_sum]
        _ = (∑ a : α, f a) ^ (n + 1) := by rw [ih, pow_succ]; ring

lemma signBit_eq_one_sub_two (a : ZMod 2) :
    SuperlinearMcsp.Walsh.signBit a = 1 - 2 * (if a ≠ 0 then (1 : Int) else 0) := by
  rcases zmod_two_eq_zero_or_one a with h | h <;>
    simp [SuperlinearMcsp.Walsh.signBit, h]

lemma sum_signBit_vector {n : Nat} (z : Bits n) :
    (∑ i : Fin n, SuperlinearMcsp.Walsh.signBit (z i)) =
      (n : Int) - 2 * (weight z : Int) := by
  have hterms :
      (∑ i : Fin n, 2 * (if z i ≠ 0 then (1 : Int) else 0)) =
        2 * (weight z : Int) := by
    calc
      _ = 2 * ∑ i : Fin n, if z i ≠ 0 then (1 : Int) else 0 := by rw [Finset.mul_sum]
      _ = 2 * (weight z : Int) := by simp [weight, Nat.cast_sum]
  calc
    ∑ i : Fin n, SuperlinearMcsp.Walsh.signBit (z i) =
        ∑ i : Fin n, (1 - 2 * (if z i ≠ 0 then (1 : Int) else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact signBit_eq_one_sub_two (z i)
    _ = (n : Int) - 2 * (weight z : Int) := by
      rw [Finset.sum_sub_distrib, hterms]
      simp

lemma sum_sampleTerm_signBit {n : Nat} (z : Bits n) :
    (∑ c : SampleChoice n, SuperlinearMcsp.Walsh.signBit (sampleTerm z c)) =
      (2 * n : Int) - 2 * (weight z : Int) := by
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  simp [sampleTerm, SuperlinearMcsp.Walsh.signBit_zero]
  rw [sum_signBit_vector]
  ring

lemma sampleRow_signBit {n d : Nat} (z : Bits n) (s : Fin d → SampleChoice n) :
    SuperlinearMcsp.Walsh.signBit (sampleRow z s) =
      ∏ i : Fin d, SuperlinearMcsp.Walsh.signBit (sampleTerm z (s i)) := by
  induction d with
  | zero => simp [sampleRow, SuperlinearMcsp.Walsh.signBit_zero]
  | succ d ih =>
      have hsum : sampleRow z s = sampleTerm z (s 0) + sampleRow z (fun i => s i.succ) := by
        simp [sampleRow, Fin.sum_univ_succ]
      rw [hsum, SuperlinearMcsp.Walsh.signBit_add, ih (fun i => s i.succ), Fin.prod_univ_succ]

lemma sum_sampleRow_signBit {n d : Nat} (z : Bits n) :
    (∑ s : Fin d → SampleChoice n, SuperlinearMcsp.Walsh.signBit (sampleRow z s)) =
      ((2 * n : Int) - 2 * (weight z : Int)) ^ d := by
  calc
    _ = ∑ s : Fin d → SampleChoice n,
        ∏ i : Fin d, SuperlinearMcsp.Walsh.signBit (sampleTerm z (s i)) := by
      apply Finset.sum_congr rfl
      intro s hs
      exact sampleRow_signBit z s
    _ = (∑ c : SampleChoice n, SuperlinearMcsp.Walsh.signBit (sampleTerm z c)) ^ d :=
      sum_pi_product (f := fun c : SampleChoice n =>
        SuperlinearMcsp.Walsh.signBit (sampleTerm z c)) d
    _ = _ := by rw [sum_sampleTerm_signBit]

def rowSuccesses {n d : Nat} (z : Bits n) : Finset (Fin d → SampleChoice n) :=
  Finset.univ.filter (fun s => sampleRow z s ≠ 0)

set_option maxHeartbeats 1000000 in
lemma rowSuccess_card_lower {n d : Nat} (hn : 0 < n) (hd : 0 < d)
    (z : Bits n) (hweight : n ≤ d * weight z) :
    (2 * n) ^ d < 4 * (rowSuccesses (d := d) z).card := by
  classical
  let R := Fin d → SampleChoice n
  have hwle : weight z ≤ n := by
    rw [weight_eq_support_card]
    calc
      (support z).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have htotal : Fintype.card R = (2 * n) ^ d := by
    simp [R, SampleChoice, Fintype.card_prod]
  have hchar := sum_sampleRow_signBit z (d := d)
  have hsuccess :
      (∑ s : R, if sampleRow z s ≠ 0 then (1 : Int) else 0) =
        ((rowSuccesses (d := d) z).card : Int) := by
    rw [← Finset.sum_filter]
    simp [rowSuccesses, R]
  have hsignCount :
      (∑ s : R, SuperlinearMcsp.Walsh.signBit (sampleRow z s)) =
        (Fintype.card R : Int) - 2 * ((rowSuccesses (d := d) z).card : Int) := by
    calc
      _ = ∑ s : R, (1 - 2 * (if sampleRow z s ≠ 0 then (1 : Int) else 0)) := by
        apply Finset.sum_congr rfl
        intro s hs
        exact signBit_eq_one_sub_two (sampleRow z s)
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsuccess]
        simp
  have hbaseNat : 2 * weight z ≤ 2 * n := Nat.mul_le_mul_left 2 hwle
  have hbaseInt : ((2 * n : Int) - 2 * (weight z : Int) : Int) =
      (2 * n - 2 * weight z : Nat) := by omega
  have hpartition :
      (Fintype.card R : Int) - 2 * ((rowSuccesses (d := d) z).card : Int) =
        ((2 * n - 2 * weight z : Nat) : Int) ^ d := by
    calc
      _ = ∑ s : R, SuperlinearMcsp.Walsh.signBit (sampleRow z s) := hsignCount.symm
      _ = ((2 * n : Int) - 2 * (weight z : Int)) ^ d := hchar
      _ = ((2 * n - 2 * weight z : Nat) : Int) ^ d := by rw [hbaseInt]
  have hratio :
      ((2 * n - 2 * weight z : Nat) : ℝ) / (2 * n) ≤ 1 - 1 / (d : ℝ) := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    have hwtR : (n : ℝ) ≤ d * (weight z : ℝ) := by exact_mod_cast hweight
    have hfrac : 1 / (d : ℝ) ≤ (weight z : ℝ) / n := by
      field_simp
      nlinarith [hwtR]
    have hcast : ((2 * n - 2 * weight z : Nat) : ℝ) =
        2 * (n : ℝ) - 2 * (weight z : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 * weight z ≤ 2 * n)]
      push_cast
      ring
    rw [hcast]
    field_simp
    nlinarith [hfrac]
  have hpow := Real.one_sub_div_pow_le_exp_neg (n := d) (t := (1 : ℝ)) (by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by omega : d ≠ 0)))
  have hexp : Real.exp (-1 : ℝ) < (1 / 2 : ℝ) := by
    rw [Real.exp_neg]
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
  have hratioPow :
      (((2 * n - 2 * weight z : Nat) : ℝ) / (2 * n)) ^ d ≤ Real.exp (-1 : ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hratio d).trans
    exact hpow
  have hbiasReal :
      ((2 * n - 2 * weight z : Nat) : ℝ) ^ d < ((2 * n : ℝ) ^ d) / 2 := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      _ = (2 * n : ℝ) ^ d * (((2 * n - 2 * weight z : Nat) : ℝ) / (2 * n)) ^ d := by
        rw [div_pow]
        field_simp
      _ ≤ (2 * n : ℝ) ^ d * Real.exp (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hratioPow (by positivity)
      _ < ((2 * n : ℝ) ^ d) / 2 := by
        have htotalPos : 0 < (2 * n : ℝ) ^ d := by positivity
        nlinarith [mul_lt_mul_of_pos_right hexp htotalPos]
  have hbiasNat : 2 * (2 * n - 2 * weight z : Nat) ^ d < (2 * n) ^ d := by
    have hreal : (2 : ℝ) * ((2 * n - 2 * weight z : Nat) : ℝ) ^ d <
        ((2 * n : ℝ) ^ d) := by nlinarith [hbiasReal]
    exact_mod_cast hreal
  have htotalInt : (Fintype.card R : Int) = (2 * n : Int) ^ d := by
    exact_mod_cast htotal
  have hbiasInt : 2 * ((2 * n - 2 * weight z : Nat) : Int) ^ d < (2 * n : Int) ^ d := by
    exact_mod_cast hbiasNat
  have hfinal : (2 * n : Int) ^ d < 4 * ((rowSuccesses (d := d) z).card : Int) := by
    rw [← htotalInt]
    omega
  exact_mod_cast hfinal

abbrev RowSeeds (n d : Nat) := Fin d → SampleChoice n

abbrev MatrixSeeds (m n d : Nat) := Fin m → RowSeeds n d

def sampledProjection {m n d : Nat} (s : MatrixSeeds m n d) (z : Bits n) : Bits m :=
  fun i => sampleRow z (s i)

lemma sampledProjection_linear {m n d : Nat} (s : MatrixSeeds m n d) (x y : Bits n) :
    sampledProjection s (x + y) = sampledProjection s x + sampledProjection s y := by
  funext i
  exact sampleRow_add x y (s i)

def RowFiber {n d : Nat} (z : Bits n) (b : ZMod 2) :=
  {s : RowSeeds n d // sampleRow z s = b}

def MatrixFiber {m n d : Nat} (z : Bits n) (y : Bits m) :=
  {s : MatrixSeeds m n d // sampledProjection s z = y}

noncomputable instance rowFiberFintype {n d : Nat} (z : Bits n) (b : ZMod 2) :
    Fintype (RowFiber (d := d) z b) := by
  letI : Finite (RowFiber (d := d) z b) :=
    Finite.of_injective (fun s : RowFiber (d := d) z b => s.1) Subtype.val_injective
  exact Fintype.ofFinite _

noncomputable instance matrixFiberFintype {m n d : Nat} (z : Bits n) (y : Bits m) :
    Fintype (MatrixFiber (d := d) z y) := by
  letI : Finite (MatrixFiber (d := d) z y) :=
    Finite.of_injective (fun s : MatrixFiber (d := d) z y => s.1) Subtype.val_injective
  exact Fintype.ofFinite _

lemma rowFiber_one_card {n d : Nat} (z : Bits n) :
    Fintype.card (RowFiber (d := d) z 1) = (rowSuccesses (d := d) z).card := by
  classical
  let e : RowFiber (d := d) z 1 ≃ rowSuccesses (d := d) z :=
    { toFun := fun s => ⟨s.1, by simp [rowSuccesses, s.2]⟩
      invFun := fun s => ⟨s.1, by
        rcases zmod_two_eq_zero_or_one (sampleRow z s.1) with h0 | h1
        · have hs : sampleRow z s.1 ≠ 0 := (Finset.mem_filter.mp s.2).2
          exact (hs h0).elim
        · exact h1⟩
      left_inv := by intro s; apply Subtype.ext; rfl
      right_inv := by intro s; apply Subtype.ext; rfl }
  calc
    Fintype.card (RowFiber (d := d) z 1) = Fintype.card (rowSuccesses (d := d) z) :=
      Fintype.card_congr e
    _ = (rowSuccesses (d := d) z).card := Fintype.card_coe _

lemma rowFiber_zero_card {n d : Nat} (z : Bits n) :
    Fintype.card (RowFiber (d := d) z 0) =
      Fintype.card (RowSeeds n d) - (rowSuccesses (d := d) z).card := by
  classical
  let p : RowSeeds n d → Prop := fun s => sampleRow z s ≠ 0
  let e : RowFiber (d := d) z 0 ≃ {s : RowSeeds n d // ¬ p s} :=
    { toFun := fun s => ⟨s.1, by simp [p, s.2]⟩
      invFun := fun s => ⟨s.1, by
        by_contra h
        exact s.2 h⟩
      left_inv := by intro s; apply Subtype.ext; rfl
      right_inv := by intro s; apply Subtype.ext; rfl }
  have hnonzero : Fintype.card {s : RowSeeds n d // p s} =
      (rowSuccesses (d := d) z).card := by
    let e' : {s : RowSeeds n d // p s} ≃ rowSuccesses (d := d) z :=
      { toFun := fun s => ⟨s.1, by simp [rowSuccesses, p, s.2]⟩
        invFun := fun s => ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
        left_inv := by intro s; apply Subtype.ext; rfl
        right_inv := by intro s; apply Subtype.ext; rfl }
    exact (Fintype.card_congr e').trans (Fintype.card_coe _)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, hnonzero]

lemma matrixFiber_card {m n d : Nat} (z : Bits n) (y : Bits m) :
    Fintype.card (MatrixFiber (d := d) z y) =
      ∏ i : Fin m, Fintype.card (RowFiber (d := d) z (y i)) := by
  classical
  let e : MatrixFiber (d := d) z y ≃ (∀ i : Fin m, RowFiber (d := d) z (y i)) :=
    { toFun := fun s i => ⟨s.1 i, congrFun s.2 i⟩
      invFun := fun r => ⟨fun i => (r i).1, by
        funext i
        exact (r i).2⟩
      left_inv := by intro s; apply Subtype.ext; rfl
      right_inv := by intro s; funext i; apply Subtype.ext; rfl }
  rw [Fintype.card_congr e]
  simp

lemma rowFiber_four_card_le {n d : Nat} (hn : 0 < n) (hd : 0 < d)
    (z : Bits n) (hweight : n ≤ d * weight z) (b : ZMod 2) :
    4 * Fintype.card (RowFiber (d := d) z b) ≤
      if b = 0 then 3 * Fintype.card (RowSeeds n d) else 4 * Fintype.card (RowSeeds n d) := by
  classical
  have htotal : Fintype.card (RowSeeds n d) = (2 * n) ^ d := by
    simp [RowSeeds, SampleChoice, Fintype.card_prod]
  have hsuccess := rowSuccess_card_lower hn hd z hweight
  have hP : (rowSuccesses (d := d) z).card ≤ Fintype.card (RowSeeds n d) :=
    (Finset.card_le_univ _)
  by_cases hb : b = 0
  · subst b
    rw [rowFiber_zero_card]
    simp only [ite_true]
    rw [← htotal] at hsuccess
    omega
  · rcases zmod_two_eq_zero_or_one b with hzero | hone
    · exact (hb hzero).elim
    · subst b
      have hone : (1 : ZMod 2) ≠ 0 := by norm_num
      simp [hone]
      rw [rowFiber_one_card]
      exact hP.trans (by rw [htotal])

lemma matrixFiber_scaled_bound {m n d k : Nat} (hn : 0 < n) (hd : 0 < d)
    (z : Bits n) (hweight : n ≤ d * weight z) (hk : k ≤ m)
    (y : Bits m) (hy : weight y ≤ k) :
    4 ^ m * Fintype.card (MatrixFiber (d := d) z y) ≤
      (2 * n) ^ (d * m) * 3 ^ (m - k) * 4 ^ k := by
  classical
  let R := Fintype.card (RowSeeds n d)
  have hR : R = (2 * n) ^ d := by simp [R, SampleChoice, Fintype.card_prod]
  have hfactor : ∀ i : Fin m,
      4 * Fintype.card (RowFiber (d := d) z (y i)) ≤
        if y i = 0 then 3 * R else 4 * R := by
    intro i
    have h := rowFiber_four_card_le hn hd z hweight (y i)
    simpa [R] using h
  have hprod :
      (∏ i : Fin m, 4 * Fintype.card (RowFiber (d := d) z (y i))) ≤
        ∏ i : Fin m, (if y i = 0 then 3 * R else 4 * R) := by
    apply Finset.prod_le_prod
    intro i hi
    exact hfactor i
  have hones : (Finset.univ.filter (fun i : Fin m => y i ≠ 0)).card = weight y := by
    rw [weight_eq_support_card]
    rfl
  have hzeros : (Finset.univ.filter (fun i : Fin m => y i = 0)).card = m - weight y := by
    have hset : Finset.univ.filter (fun i : Fin m => y i = 0) =
        Finset.univ \ support y := by
      ext i
      simp [support]
    rw [hset, Finset.card_sdiff_of_subset (Finset.subset_univ (support y))]
    simp [weight_eq_support_card]
  have hproduct :
      (∏ i : Fin m, if y i = 0 then 3 * R else 4 * R) =
        R ^ m * 3 ^ (m - weight y) * 4 ^ (weight y) := by
    have hif : ∀ i : Fin m,
        (if y i = 0 then 3 * R else 4 * R) =
          if i ∈ support y then 4 * R else 3 * R := by
      intro i
      by_cases hi : y i = 0 <;> simp [support, hi]
    simp_rw [hif]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const]
    have hnotSupport :
        (Finset.univ.filter (fun i : Fin m => i ∉ support y)).card = m - weight y := by
      calc
        _ = (Finset.univ.filter (fun i : Fin m => y i = 0)).card := by
          congr 1
          ext i
          simp [support]
        _ = m - weight y := hzeros
    have hsupportFilter :
        (Finset.univ.filter (fun i : Fin m => i ∈ support y)).card = (support y).card := by
      simp
    rw [hsupportFilter, ← weight_eq_support_card, hnotSupport]
    have hpow : weight y + (m - weight y) = m := by omega
    rw [mul_pow, mul_pow]
    calc
      (4 ^ weight y * R ^ weight y) * (3 ^ (m - weight y) * R ^ (m - weight y)) =
          (4 ^ weight y * 3 ^ (m - weight y)) *
            (R ^ weight y * R ^ (m - weight y)) := by ac_rfl
      _ = (4 ^ weight y * 3 ^ (m - weight y)) * R ^ m := by
        rw [← pow_add, hpow]
      _ = R ^ m * 3 ^ (m - weight y) * 4 ^ weight y := by ac_rfl
  have hmono : 3 ^ (m - weight y) * 4 ^ (weight y) ≤
      3 ^ (m - k) * 4 ^ k := by
    have hdiff : m - weight y = (m - k) + (k - weight y) := by omega
    rw [hdiff, pow_add]
    calc
      3 ^ (m - k) * 3 ^ (k - weight y) * 4 ^ (weight y) =
          3 ^ (m - k) * (3 ^ (k - weight y) * 4 ^ (weight y)) := by ring
      _ ≤
          3 ^ (m - k) * (4 ^ (k - weight y) * 4 ^ (weight y)) :=
        Nat.mul_le_mul_left _ <| Nat.mul_le_mul_right _ <|
          Nat.pow_le_pow_left (by omega) _
      _ = 3 ^ (m - k) * 4 ^ k := by
            have h4 : 4 ^ (k - weight y) * 4 ^ weight y = 4 ^ k := by
              rw [← pow_add, Nat.sub_add_cancel (by omega : weight y ≤ k)]
            rw [h4]
  calc
    4 ^ m * Fintype.card (MatrixFiber (d := d) z y) =
        ∏ i : Fin m, 4 * Fintype.card (RowFiber (d := d) z (y i)) := by
          rw [matrixFiber_card, Finset.prod_mul_distrib]
          simp
    _ ≤ ∏ i : Fin m, if y i = 0 then 3 * R else 4 * R := hprod
    _ = R ^ m * 3 ^ (m - weight y) * 4 ^ (weight y) := hproduct
    _ ≤ R ^ m * 3 ^ (m - k) * 4 ^ k := by
          calc
            R ^ m * 3 ^ (m - weight y) * 4 ^ (weight y) =
                R ^ m * (3 ^ (m - weight y) * 4 ^ (weight y)) := by ac_rfl
            _ ≤ R ^ m * (3 ^ (m - k) * 4 ^ k) := Nat.mul_le_mul_left _ hmono
            _ = R ^ m * 3 ^ (m - k) * 4 ^ k := by ac_rfl
    _ = (2 * n) ^ (d * m) * 3 ^ (m - k) * 4 ^ k := by rw [hR, ← pow_mul]

abbrev LowInputs (m : Nat) := {x : Bits m // x ≠ 0 ∧ weight x ≤ m / 4096}
abbrev LowOutputs (m : Nat) := {y : Bits m // weight y ≤ m / 4096}

def badMatricesFor {m n d : Nat} (z : Bits n) : Finset (MatrixSeeds m n d) :=
  Finset.univ.filter (fun s => weight (sampledProjection s z) ≤ m / 4096)

def badMatricesAll {m n d : Nat} (C : LowInputs m → Bits n) :
    Finset (MatrixSeeds m n d) :=
  Finset.univ.filter (fun s => ∃ x : LowInputs m,
    weight (sampledProjection s (C x)) ≤ m / 4096)

lemma lowInputs_card_le {m : Nat} (hm : 4096 < m) :
    Fintype.card (LowInputs m) ≤ 2 ^ (m / 8) := by
  classical
  let e : LowInputs m ↪ {x : Bits m // weight x ≤ m / 4096} :=
    ⟨fun x => ⟨x.1, x.2.2⟩, by
      intro x y h
      have hv : x.1 = y.1 :=
        congrArg (fun u : {x : Bits m // weight x ≤ m / 4096} => u.1) h
      exact Subtype.ext hv⟩
  exact Fintype.card_le_of_injective e e.injective |>.trans (low_weight_count_bound hm)

lemma badMatricesFor_scaled_bound {m n d : Nat} (hm : 4096 < m)
    (hn : 0 < n) (hd : 0 < d) (z : Bits n) (hweight : n ≤ d * weight z) :
    4 ^ m * (badMatricesFor (m := m) (n := n) (d := d) z).card ≤
      (2 * n) ^ (d * m) * 2 ^ (m / 8) * 3 ^ (m - m / 4096) * 4 ^ (m / 4096) := by
  classical
  let B := {s : MatrixSeeds m n d // weight (sampledProjection s z) ≤ m / 4096}
  let e : B ≃ Σ y : LowOutputs m, MatrixFiber (d := d) z y.1 :=
    { toFun := fun s => ⟨⟨sampledProjection s.1 z, s.2⟩, ⟨s.1, rfl⟩⟩
      invFun := fun p => ⟨p.2.1, by rw [p.2.2]; exact p.1.2⟩
      left_inv := by
        intro s
        apply Subtype.ext
        rfl
      right_inv := by
        rintro ⟨⟨y, hy⟩, ⟨s, hs⟩⟩
        cases hs
        rfl }
  have hcard : (badMatricesFor (m := m) (n := n) (d := d) z).card =
      ∑ y : LowOutputs m, Fintype.card (MatrixFiber (d := d) z y.1) := by
    calc
      (badMatricesFor (m := m) (n := n) (d := d) z).card = Fintype.card B := by
        simp [badMatricesFor, B, Fintype.card_subtype]
      _ = Fintype.card (Σ y : LowOutputs m, MatrixFiber (d := d) z y.1) :=
        Fintype.card_congr e
      _ = _ := by simp
  have houtputs : Fintype.card (LowOutputs m) ≤ 2 ^ (m / 8) := by
    simpa [LowOutputs] using (low_weight_count_bound (m := m) hm)
  calc
    4 ^ m * (badMatricesFor (m := m) (n := n) (d := d) z).card =
        ∑ y : LowOutputs m, 4 ^ m * Fintype.card (MatrixFiber (d := d) z y.1) := by
      rw [hcard, Finset.mul_sum]
    _ ≤ ∑ y : LowOutputs m,
        (2 * n) ^ (d * m) * 3 ^ (m - m / 4096) * 4 ^ (m / 4096) := by
      apply Finset.sum_le_sum
      intro y hy
      exact matrixFiber_scaled_bound hn hd z hweight (Nat.div_le_self _ _) y.1 y.2
    _ = Fintype.card (LowOutputs m) *
        ((2 * n) ^ (d * m) * 3 ^ (m - m / 4096) * 4 ^ (m / 4096)) := by simp
    _ ≤ 2 ^ (m / 8) *
        ((2 * n) ^ (d * m) * 3 ^ (m - m / 4096) * 4 ^ (m / 4096)) :=
      Nat.mul_le_mul_right _ houtputs
    _ = (2 * n) ^ (d * m) * 2 ^ (m / 8) * 3 ^ (m - m / 4096) * 4 ^ (m / 4096) := by ring

lemma badMatricesAll_scaled_bound {m n d : Nat} (hm : 4096 < m)
    (hn : 0 < n) (hd : 0 < d) (C : LowInputs m → Bits n)
    (hC : ∀ x, n ≤ d * weight (C x)) :
    4 ^ m * (badMatricesAll (m := m) (n := n) (d := d) C).card ≤
      (2 * n) ^ (d * m) * 2 ^ (m / 4) *
        3 ^ (m - m / 4096) * 4 ^ (m / 4096) := by
  classical
  let A := (2 * n) ^ (d * m)
  let T := 3 ^ (m - m / 4096) * 4 ^ (m / 4096)
  have hcard : (badMatricesAll (m := m) (n := n) (d := d) C).card ≤
      ∑ x : LowInputs m, (badMatricesFor (m := m) (n := n) (d := d) (C x)).card := by
    have hsubset : badMatricesAll (m := m) (n := n) (d := d) C ⊆
        Finset.univ.biUnion (fun x : LowInputs m =>
          badMatricesFor (m := m) (n := n) (d := d) (C x)) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, ⟨x, hx⟩⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    calc
      _ ≤ (Finset.univ.biUnion (fun x : LowInputs m =>
          badMatricesFor (m := m) (n := n) (d := d) (C x))).card := Finset.card_mono hsubset
      _ ≤ ∑ x ∈ (Finset.univ : Finset (LowInputs m)),
          (badMatricesFor (m := m) (n := n) (d := d) (C x)).card := Finset.card_biUnion_le
      _ = _ := by simp
  have hfor : ∀ x : LowInputs m,
      4 ^ m * (badMatricesFor (m := m) (n := n) (d := d) (C x)).card ≤ A * 2 ^ (m / 8) * T := by
    intro x
    simpa [A, T, Nat.mul_assoc] using
      (badMatricesFor_scaled_bound hm hn hd (C x) (hC x))
  have hpow : 2 ^ (m / 8) * 2 ^ (m / 8) ≤ 2 ^ (m / 4) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc
    4 ^ m * (badMatricesAll (m := m) (n := n) (d := d) C).card ≤
        4 ^ m * ∑ x : LowInputs m,
          (badMatricesFor (m := m) (n := n) (d := d) (C x)).card :=
      Nat.mul_le_mul_left _ hcard
    _ = ∑ x : LowInputs m,
          4 ^ m * (badMatricesFor (m := m) (n := n) (d := d) (C x)).card := by
      rw [Finset.mul_sum]
    _ ≤ ∑ x : LowInputs m, A * 2 ^ (m / 8) * T := by
      apply Finset.sum_le_sum
      intro x hx
      exact hfor x
    _ = Fintype.card (LowInputs m) * (A * 2 ^ (m / 8) * T) := by simp
    _ ≤ 2 ^ (m / 8) * (A * 2 ^ (m / 8) * T) :=
      Nat.mul_le_mul_right _ (lowInputs_card_le hm)
    _ = A * (2 ^ (m / 8) * 2 ^ (m / 8)) * T := by ring
    _ ≤ A * 2 ^ (m / 4) * T := by
      exact Nat.mul_le_mul_right T (Nat.mul_le_mul_left A hpow)
    _ = (2 * n) ^ (d * m) * 2 ^ (m / 4) *
        3 ^ (m - m / 4096) * 4 ^ (m / 4096) := by simp [A, T, Nat.mul_assoc]

lemma low_output_tail_margin {m : Nat} (hm : 4096 < m) :
    2 ^ (m / 4) * 3 ^ (m - m / 4096) < 4 ^ (m - m / 4096) := by
  let k := m / 4096
  let t := m - k
  let q := t / 8
  let r := t % 8
  have hdecomp : 8 * q + r = t := by dsimp [q, r]; omega
  have hr : r < 8 := by dsimp [r]; exact Nat.mod_lt _ (by omega)
  have hmargin : m / 4 < 3 * q := by dsimp [q, t, k]; omega
  have h3block : 3 ^ 8 ≤ 2 ^ 13 := by norm_num
  have hrem : 3 ^ r ≤ 2 ^ (2 * r) := by
    calc
      3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
      _ = 2 ^ (2 * r) := by rw [show 4 = 2 ^ 2 by norm_num, pow_mul]
  have h3 : 3 ^ t ≤ 2 ^ (13 * q + 2 * r) := by
    calc
      3 ^ t = 3 ^ (8 * q + r) := by rw [hdecomp]
      _ = (3 ^ 8) ^ q * 3 ^ r := by rw [pow_add, pow_mul]
      _ ≤ (2 ^ 13) ^ q * 2 ^ (2 * r) := Nat.mul_le_mul
        (Nat.pow_le_pow_left h3block q) hrem
      _ = 2 ^ (13 * q + 2 * r) := by rw [← pow_mul, ← pow_add]
  have h4 : 4 ^ t = 2 ^ (16 * q + 2 * r) := by
    calc
      4 ^ t = (2 ^ 2) ^ t := by norm_num
      _ = 2 ^ (2 * t) := by rw [pow_mul]
      _ = 2 ^ (16 * q + 2 * r) := by
        exact congrArg (fun e : Nat => 2 ^ e) (by omega)
  have hexp : m / 4 + 13 * q + 2 * r < 16 * q + 2 * r := by omega
  calc
    2 ^ (m / 4) * 3 ^ t ≤ 2 ^ (m / 4) * 2 ^ (13 * q + 2 * r) :=
      Nat.mul_le_mul_left _ h3
    _ = 2 ^ (m / 4 + 13 * q + 2 * r) := by
      rw [← pow_add]
      exact congrArg (fun e : Nat => 2 ^ e) (by omega)
    _ < 2 ^ (16 * q + 2 * r) := Nat.pow_lt_pow_right (by norm_num) hexp
    _ = 4 ^ t := h4.symm

lemma low_output_tail_scaled {m : Nat} (hm : 4096 < m) :
    2 ^ (m / 4) * 3 ^ (m - m / 4096) * 4 ^ (m / 4096) < 4 ^ m := by
  calc
    _ < 4 ^ (m - m / 4096) * 4 ^ (m / 4096) :=
      mul_lt_mul_of_pos_right (low_output_tail_margin hm) (by positivity)
    _ = 4 ^ m := by
      rw [← pow_add]
      exact congrArg (fun e : Nat => 4 ^ e) (by omega)

theorem exists_good_projection {m n d : Nat} (hm : 4096 < m)
    (hn : 0 < n) (hd : 0 < d) (C : LowInputs m → Bits n)
    (hC : ∀ x, n ≤ d * weight (C x)) :
    ∃ s : MatrixSeeds m n d, ∀ x : LowInputs m,
      m / 4096 < weight (sampledProjection s (C x)) := by
  classical
  have htotal : Fintype.card (MatrixSeeds m n d) = (2 * n) ^ (d * m) := by
    have hrow : Fintype.card (RowSeeds n d) = (2 * n) ^ d := by
      simp [RowSeeds, SampleChoice, Fintype.card_prod]
    calc
      Fintype.card (MatrixSeeds m n d) = Fintype.card (RowSeeds n d) ^ m := by
        simp [MatrixSeeds]
      _ = ((2 * n) ^ d) ^ m := by rw [hrow]
      _ = (2 * n) ^ (d * m) := by rw [pow_mul]
  have hstrict : 4 ^ m * (badMatricesAll (m := m) (n := n) (d := d) C).card <
      4 ^ m * Fintype.card (MatrixSeeds m n d) := by
    calc
      _ ≤ (2 * n) ^ (d * m) * 2 ^ (m / 4) *
          3 ^ (m - m / 4096) * 4 ^ (m / 4096) :=
        badMatricesAll_scaled_bound hm hn hd C hC
      _ < (2 * n) ^ (d * m) * 4 ^ m := by
        rw [mul_assoc]
        have hA : 0 < (2 * n) ^ (d * m) := by positivity
        simpa [Nat.mul_assoc] using
          (mul_lt_mul_of_pos_left (low_output_tail_scaled hm) hA)
      _ = 4 ^ m * Fintype.card (MatrixSeeds m n d) := by rw [htotal]; ring
  have hcardlt : (badMatricesAll (m := m) (n := n) (d := d) C).card <
      Fintype.card (MatrixSeeds m n d) := by
    exact (Nat.mul_lt_mul_left (by positivity : 0 < 4 ^ m)).1 hstrict
  obtain ⟨s, hs, hnotbad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hcardlt
  refine ⟨s, ?_⟩
  intro x
  by_contra hlarge
  apply hnotbad
  simp only [badMatricesAll, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨x, Nat.not_lt.mp hlarge⟩


end SuperlinearMcsp.CodeSampling
