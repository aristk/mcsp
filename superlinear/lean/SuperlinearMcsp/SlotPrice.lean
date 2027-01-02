/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import SuperlinearMcsp.Energy

/-!
# Integer slot splitting for the pair price

An integer width is divided as evenly as possible among numbered slots. The
power sum differs from the continuous equal split by at most one per slot.
-/

open scoped BigOperators

namespace SuperlinearMcsp.SlotPrice

noncomputable section

def balancedWidth (n k : ℕ) (i : Fin k) : ℕ :=
  n / k + if i.val < n % k then 1 else 0

def ceilSlots (n k : ℕ) : ℕ :=
  n / k + if n % k = 0 then 0 else 1

def splitPower (n k : ℕ) : ℝ :=
  ∑ i : Fin k, (balancedWidth n k i : ℝ) ^ Price.beta

private theorem delta_nonneg : 0 ≤ Price.delta := by norm_num [Price.delta]

private theorem delta_le_one : Price.delta ≤ 1 := by norm_num [Price.delta]

private theorem beta_ge_one : 1 ≤ Price.beta := by
  unfold Price.beta
  linarith [delta_nonneg]

private theorem beta_eq : Price.beta = 1 + Price.delta := rfl

private theorem successor_power_bound (q : ℕ) (hq : 1 ≤ q) :
    ((q + 1 : ℕ) : ℝ) ^ Price.beta ≤ (q : ℝ) ^ Price.beta +
      Price.beta * (q : ℝ) ^ Price.delta + 1 := by
  let x : ℝ := q
  have hx : 1 ≤ x := by simpa [x] using (show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hd := Price.delta
  have hrec : 0 ≤ 1 / x := by positivity
  have hbern : (1 + 1 / x) ^ Price.delta ≤ 1 + Price.delta * (1 / x) :=
    rpow_one_add_le_one_add_mul_self (by linarith [hrec]) delta_nonneg delta_le_one
  have hfactor : x * (1 + 1 / x) = x + 1 := by field_simp
  have hδ : (x + 1) ^ Price.delta ≤ x ^ Price.delta * (1 + Price.delta / x) := by
    rw [← hfactor, Real.mul_rpow (le_of_lt hxpos) (by positivity)]
    calc
      x ^ Price.delta * (1 + 1 / x) ^ Price.delta ≤
          x ^ Price.delta * (1 + Price.delta * (1 / x)) :=
        mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg (le_trans (by norm_num) hx) _)
      _ = x ^ Price.delta * (1 + Price.delta / x) := by ring
  have hβ : (x + 1) ^ Price.beta = (x + 1) * (x + 1) ^ Price.delta := by
    calc
      (x + 1) ^ Price.beta = (x + 1) ^ (1 + Price.delta) := by rw [beta_eq]
      _ = (x + 1) ^ 1 * (x + 1) ^ Price.delta := Real.rpow_add (by positivity) _ _
      _ = (x + 1) * (x + 1) ^ Price.delta := by rw [Real.rpow_one]
  have hqβ : x ^ Price.beta = x * x ^ Price.delta := by
    calc
      x ^ Price.beta = x ^ (1 + Price.delta) := by rw [beta_eq]
      _ = x ^ 1 * x ^ Price.delta := Real.rpow_add hxpos _ _
      _ = x * x ^ Price.delta := by rw [Real.rpow_one]
  have hsub : x ^ (Price.delta - 1) = x ^ Price.delta / x :=
    by simpa [Real.rpow_one] using Real.rpow_sub hxpos Price.delta 1
  have hp0 : 0 ≤ Price.delta := delta_nonneg
  have hpow : x ^ (Price.delta - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [delta_le_one])
  calc
    ((q + 1 : ℕ) : ℝ) ^ Price.beta = (x + 1) ^ Price.beta := by simp [x]
    _ = (x + 1) * (x + 1) ^ Price.delta := hβ
    _ ≤ (x + 1) * (x ^ Price.delta * (1 + Price.delta / x)) := by
      exact mul_le_mul_of_nonneg_left hδ (by positivity)
    _ = x ^ Price.beta + Price.beta * x ^ Price.delta +
        Price.delta * x ^ (Price.delta - 1) := by
      rw [hsub, hqβ, beta_eq]
      field_simp [ne_of_gt hxpos]
      ring
    _ ≤ x ^ Price.beta + Price.beta * x ^ Price.delta + 1 := by
      have h := mul_le_mul_of_nonneg_left hpow hp0
      nlinarith [h, delta_le_one]

private theorem card_fin_lt (k r : ℕ) (hr : r ≤ k) :
    (Finset.univ.filter (fun i : Fin k => i.val < r)).card = r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hrk : r < k := by omega
      have hEq : Finset.univ.filter (fun i : Fin k => i.val < r + 1) =
          insert ⟨r, hrk⟩ (Finset.univ.filter (fun i : Fin k => i.val < r)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          by_cases heq : i = ⟨r, hrk⟩
          · exact Or.inl heq
          · right
            have hne : i.val ≠ r := fun hv => heq (Fin.ext hv)
            omega
        · intro hi
          rcases hi with heq | hi
          · subst i
            exact Nat.lt_succ_self r
          · omega
      rw [hEq, Finset.card_insert_of_notMem]
      · simpa using congrArg Nat.succ (ih (by omega))
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega

theorem balancedWidth_sum (n k : ℕ) (hk : 0 < k) :
    (∑ i : Fin k, balancedWidth n k i) = n := by
  let r := n % k
  have hr : r ≤ k := Nat.le_of_lt (Nat.mod_lt n hk)
  have hcount : (Finset.univ.filter (fun i : Fin k => i.val < r)).card = r :=
    card_fin_lt k r hr
  have hones : (∑ i : Fin k, if i.val < r then 1 else 0) = r := by
    have hc := Finset.card_filter (fun i : Fin k => i.val < r) (Finset.univ : Finset (Fin k))
    simp [hcount] at hc ⊢
  calc
    (∑ i : Fin k, balancedWidth n k i) =
        (∑ _i : Fin k, n / k) + ∑ i : Fin k, if i.val < r then 1 else 0 := by
      simp [balancedWidth, r, Finset.sum_add_distrib]
    _ = k * (n / k) + r := by simp [hones]
    _ = n := by
      have h := Nat.div_add_mod n k
      omega

theorem balancedWidth_le_ceilSlots (n k : ℕ) (i : Fin k) :
    balancedWidth n k i ≤ ceilSlots n k := by
  unfold balancedWidth ceilSlots
  by_cases hr : n % k = 0
  · simp [hr]
  · simp [hr]
    split_ifs <;> omega

theorem balancedWidth_floor_le (n k : ℕ) (i : Fin k) :
    n / k ≤ balancedWidth n k i := by
  unfold balancedWidth
  omega

theorem balancedWidth_is_floor_or_successor (n k : ℕ) (i : Fin k) :
    balancedWidth n k i = n / k ∨ balancedWidth n k i = n / k + 1 := by
  unfold balancedWidth
  split_ifs <;> simp

theorem ceilSlots_covers (n k : ℕ) (hk : 0 < k) : n ≤ k * ceilSlots n k := by
  have hr : n % k < k := Nat.mod_lt n hk
  have hdiv := Nat.div_add_mod n k
  unfold ceilSlots
  by_cases hrem : n % k = 0
  · simp [hrem]
    omega
  · simp [hrem]
    rw [Nat.mul_add]
    omega

theorem ceilSlots_minimal (n k c : ℕ) (hk : 0 < k) (h : n ≤ k * c) :
    ceilSlots n k ≤ c := by
  have hr : n % k < k := Nat.mod_lt n hk
  have hdiv := Nat.div_add_mod n k
  unfold ceilSlots
  by_cases hrem : n % k = 0
  · simp [hrem]
    have hq : n / k ≤ c := Nat.div_le_of_le_mul h
    omega
  · simp [hrem]
    have hstrict : k * (n / k) < k * c := by omega
    have hqc : n / k < c := Nat.lt_of_mul_lt_mul_left hstrict
    omega

theorem splitPower_le_mean (n k : ℕ) (hk : 0 < k) :
    splitPower n k ≤ (k : ℝ) * ((n : ℝ) / k) ^ Price.beta + k := by
  let q := n / k
  let r := n % k
  have hrk : r ≤ k := Nat.le_of_lt (Nat.mod_lt n hk)
  have hcount := card_fin_lt k r hrk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hqR : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  have hrR : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hcountR : ((Finset.univ.filter (fun i : Fin k => i.val < r)).card : ℝ) = r := by
    exact_mod_cast hcount
  have hdivmod : (n : ℝ) = (k : ℝ) * q + r := by
    have h : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hc : (k : ℝ) * ((n / k : ℕ) : ℝ) + ((n % k : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast h
    simpa [q, r] using hc.symm
  by_cases hq : q = 0
  · have hpoint (i : Fin k) :
        (balancedWidth n k i : ℝ) ^ Price.beta ≤ 1 := by
      have hb : (balancedWidth n k i : ℝ) ≤ 1 := by
        simp [balancedWidth, q, hq]
        split_ifs <;> norm_num
      exact Real.rpow_le_one (Nat.cast_nonneg _) hb (by linarith [beta_ge_one])
    have hsum : splitPower n k ≤ k := by
      unfold splitPower
      calc
        (∑ i : Fin k, (balancedWidth n k i : ℝ) ^ Price.beta) ≤
            ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum (fun i hi => hpoint i)
        _ = k := by simp
    have hmean : 0 ≤ (k : ℝ) * ((n : ℝ) / k) ^ Price.beta := by positivity
    linarith
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have hqRpos : 0 < (q : ℝ) := by exact_mod_cast hqpos
    have hsec := successor_power_bound q (Nat.succ_le_of_lt hqpos)
    have hpoint (i : Fin k) :
        (balancedWidth n k i : ℝ) ^ Price.beta ≤
          (q : ℝ) ^ Price.beta + if i.val < r then
            Price.beta * (q : ℝ) ^ Price.delta + 1 else 0 := by
      by_cases hi : i.val < r
      · simp [balancedWidth, q, r, hi]
        simpa [q, add_assoc] using hsec
      · simp [balancedWidth, q, r, hi]
    have hif : (∑ i : Fin k, if i.val < r then
          Price.beta * (q : ℝ) ^ Price.delta + 1 else 0) =
        (r : ℝ) * (Price.beta * (q : ℝ) ^ Price.delta + 1) := by
      rw [← Finset.sum_filter]
      simp [hcountR, mul_comm]
      ring
    have hsum : splitPower n k ≤
        (k : ℝ) * (q : ℝ) ^ Price.beta +
          (r : ℝ) * (Price.beta * (q : ℝ) ^ Price.delta + 1) := by
      unfold splitPower
      calc
        (∑ i : Fin k, (balancedWidth n k i : ℝ) ^ Price.beta) ≤
            ∑ i : Fin k, ((q : ℝ) ^ Price.beta + if i.val < r then
              Price.beta * (q : ℝ) ^ Price.delta + 1 else 0) :=
          Finset.sum_le_sum (fun i hi => hpoint i)
        _ = (k : ℝ) * (q : ℝ) ^ Price.beta +
            (r : ℝ) * (Price.beta * (q : ℝ) ^ Price.delta + 1) := by
          rw [Finset.sum_add_distrib]
          simp [hif]
    have hscale :
        (k : ℝ) * ((n : ℝ) / k) ^ Price.beta ≥
          (k : ℝ) * (q : ℝ) ^ Price.beta + (r : ℝ) * Price.beta * (q : ℝ) ^ Price.delta := by
      have hratio : (n : ℝ) / k = (q : ℝ) * (1 + (r : ℝ) / ((k : ℝ) * q)) := by
        rw [hdivmod]
        field_simp [ne_of_gt hkR, ne_of_gt hqRpos]

      have hrec' : 0 ≤ (r : ℝ) / ((k : ℝ) * q) := by positivity
      have hBern : 1 + Price.beta * ((r : ℝ) / ((k : ℝ) * q)) ≤
          (1 + (r : ℝ) / ((k : ℝ) * q)) ^ Price.beta :=
        one_add_mul_self_le_rpow_one_add (by linarith [hrec']) beta_ge_one
      have hqβ : (q : ℝ) ^ Price.beta = (q : ℝ) * (q : ℝ) ^ Price.delta := by
        rw [beta_eq, Real.rpow_add hqRpos, Real.rpow_one]
      have hqpowpos : 0 ≤ (q : ℝ) ^ Price.beta := Real.rpow_nonneg hqR _
      have hfactorNonneg : 0 ≤ (k : ℝ) * (q : ℝ) ^ Price.beta :=
        mul_nonneg (Nat.cast_nonneg k) hqpowpos
      have hmul := mul_le_mul_of_nonneg_left hBern
        hfactorNonneg
      calc
        (k : ℝ) * ((n : ℝ) / k) ^ Price.beta =
            (k : ℝ) * (q : ℝ) ^ Price.beta *
              (1 + (r : ℝ) / ((k : ℝ) * q)) ^ Price.beta := by
          rw [hratio, Real.mul_rpow hqR (by positivity)]
          ring
        _ ≥ (k : ℝ) * (q : ℝ) ^ Price.beta *
              (1 + Price.beta * ((r : ℝ) / ((k : ℝ) * q))) := hmul
        _ = (k : ℝ) * (q : ℝ) ^ Price.beta +
              (r : ℝ) * Price.beta * (q : ℝ) ^ Price.delta := by
          rw [hqβ]
          field_simp [ne_of_gt hkR, ne_of_gt hqRpos]
    calc
      splitPower n k ≤
          (k : ℝ) * (q : ℝ) ^ Price.beta +
            (r : ℝ) * (Price.beta * (q : ℝ) ^ Price.delta + 1) := hsum
      _ ≤ (k : ℝ) * ((n : ℝ) / k) ^ Price.beta + k := by
        have hrle : (r : ℝ) ≤ k := by exact_mod_cast hrk
        nlinarith [hscale]

theorem splitPower_le_scaled (n k : ℕ) (hk : 0 < k) :
    splitPower n k ≤ (k : ℝ) ^ (1 - Price.beta) * (n : ℝ) ^ Price.beta + k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hdiv : ((n : ℝ) / k) ^ Price.beta = (n : ℝ) ^ Price.beta / (k : ℝ) ^ Price.beta :=
    Real.div_rpow (Nat.cast_nonneg n) hkR.le Price.beta
  have hsub : (k : ℝ) ^ (1 - Price.beta) = (k : ℝ) / (k : ℝ) ^ Price.beta :=
    by simpa [Real.rpow_one] using Real.rpow_sub hkR 1 Price.beta
  have hid : (k : ℝ) * ((n : ℝ) / k) ^ Price.beta =
      (k : ℝ) ^ (1 - Price.beta) * (n : ℝ) ^ Price.beta := by
    rw [hdiv, hsub]
    field_simp [ne_of_gt hkR]
  rw [← hid]
  exact splitPower_le_mean n k hk

def highStayActual (d a b v : ℕ) : ℝ :=
  splitPower (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4)) +
    splitPower (b - min a b / v) (3 * (Energy.mStar d / 4)) +
    splitPower (24 * (min a b / v)) (Energy.mStar d / 2)

def highMoveActual (d a b : ℕ) : ℝ :=
  splitPower (a + b) (2 * Energy.mStar d)

def lowStayActual (d a b : ℕ) : ℝ :=
  splitPower a (3 * (Energy.mStar d / 4)) +
    splitPower b (3 * (Energy.mStar d / 4)) +
    splitPower 0 (Energy.mStar d / 2)

def lowMoveActual (d a b v : ℕ) : ℝ :=
  splitPower (a + b - min a b / v) (2 * Energy.mStar d)

def highAverageActual (d a b v : ℕ) : ℝ :=
  (highStayActual d a b v + highMoveActual d a b) / 2

def lowAverageActual (d a b v : ℕ) : ℝ :=
  (lowStayActual d a b + lowMoveActual d a b v) / 2

def selectedHighActual (d a b v : ℕ) : ℝ :=
  min (highStayActual d a b v) (highMoveActual d a b)

def selectedLowActual (d a b v : ℕ) : ℝ :=
  min (lowStayActual d a b) (lowMoveActual d a b v)

private theorem four_dvd_mStar (d : ℕ) (hd : 2 ∣ d) : 4 ∣ Energy.mStar d := by
  rcases hd with ⟨t, rfl⟩
  refine ⟨2 * t ^ 2, ?_⟩
  simp [Energy.mStar]
  ring

private theorem two_dvd_mStar (d : ℕ) : 2 ∣ Energy.mStar d := by
  refine ⟨d ^ 2, ?_⟩
  simp [Energy.mStar]

private theorem quarter_cast (d : ℕ) (hd : 2 ∣ d) :
    ((Energy.mStar d / 4 : ℕ) : ℝ) = (Energy.mStar d : ℝ) / 4 := by
  exact Nat.cast_div (four_dvd_mStar d hd) (by norm_num)

private theorem half_cast (d : ℕ) :
    ((Energy.mStar d / 2 : ℕ) : ℝ) = (Energy.mStar d : ℝ) / 2 := by
  exact Nat.cast_div (two_dvd_mStar d) (by norm_num)

private theorem count_threeQuarter_cast (d : ℕ) (hd : 2 ∣ d) :
    ((3 * (Energy.mStar d / 4) : ℕ) : ℝ) = (3 / 4 : ℝ) * (Energy.mStar d : ℝ) := by
  rw [Nat.cast_mul, quarter_cast d hd]
  ring

private theorem count_double_cast (d : ℕ) :
    ((2 * Energy.mStar d : ℕ) : ℝ) = 2 * (Energy.mStar d : ℝ) := by norm_num

private theorem coefficient_threeQuarter (d : ℕ) (hd : 2 ∣ d) :
    ((3 * (Energy.mStar d / 4) : ℕ) : ℝ) ^ (1 - Price.beta) =
      Energy.bundleScale d * (4 / 3 : ℝ) ^ Price.delta := by
  have hcount := count_threeQuarter_cast d hd
  have hmnonneg : 0 ≤ (Energy.mStar d : ℝ) := Nat.cast_nonneg _
  have hcoeff : (3 / 4 : ℝ) ^ (1 - Price.beta) = (4 / 3 : ℝ) ^ Price.delta := by
    rw [show 1 - Price.beta = -Price.delta by rw [beta_eq]; ring,
      Real.rpow_neg_eq_inv_rpow]
    norm_num
  rw [hcount, Real.mul_rpow (by norm_num) hmnonneg, hcoeff]
  unfold Energy.bundleScale
  ring

private theorem coefficient_half (d : ℕ) :
    ((Energy.mStar d / 2 : ℕ) : ℝ) ^ (1 - Price.beta) =
      Energy.bundleScale d * (2 : ℝ) ^ Price.delta := by
  have hcount : ((Energy.mStar d / 2 : ℕ) : ℝ) =
      (1 / 2 : ℝ) * (Energy.mStar d : ℝ) := by rw [half_cast]; ring
  have hmnonneg : 0 ≤ (Energy.mStar d : ℝ) := Nat.cast_nonneg _
  have hcoeff : (1 / 2 : ℝ) ^ (1 - Price.beta) = (2 : ℝ) ^ Price.delta := by
    rw [show 1 - Price.beta = -Price.delta by rw [beta_eq]; ring,
      Real.rpow_neg_eq_inv_rpow]
    norm_num
  rw [hcount, Real.mul_rpow (by norm_num) hmnonneg, hcoeff]
  unfold Energy.bundleScale
  ring

private theorem coefficient_double (d : ℕ) :
    ((2 * Energy.mStar d : ℕ) : ℝ) ^ (1 - Price.beta) =
      Energy.bundleScale d * (1 / 2 : ℝ) ^ Price.delta := by
  have hcount := count_double_cast d
  have hmnonneg : 0 ≤ (Energy.mStar d : ℝ) := Nat.cast_nonneg _
  have hcoeff : (2 : ℝ) ^ (1 - Price.beta) = (1 / 2 : ℝ) ^ Price.delta := by
    rw [show 1 - Price.beta = -Price.delta by rw [beta_eq]; ring,
      Real.rpow_neg_eq_inv_rpow]
    norm_num
  rw [hcount, Real.mul_rpow (by norm_num) hmnonneg, hcoeff]
  unfold Energy.bundleScale
  ring

private theorem quarter_slots_pos (d : ℕ) (hd : 4 ≤ d) :
    0 < Energy.mStar d / 4 := by
  have hmR : (8 : ℝ) ≤ (Energy.mStar d : ℝ) := by
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have hsquare : (16 : ℝ) ≤ (d : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((d : ℝ) - 4)]
    simp only [Energy.mStar, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    nlinarith [hsquare]
  have hm : 8 ≤ Energy.mStar d := by exact_mod_cast hmR
  omega

private theorem split_quarter_bound (d n : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d) :
    splitPower n (3 * (Energy.mStar d / 4)) ≤
      Energy.bundleScale d * (4 / 3 : ℝ) ^ Price.delta *
        (n : ℝ) ^ Price.beta + ((3 * (Energy.mStar d / 4) : ℕ) : ℝ) := by
  have hk : 0 < 3 * (Energy.mStar d / 4) := by
    have := quarter_slots_pos d hd
    omega
  calc
    splitPower n (3 * (Energy.mStar d / 4)) ≤
        (3 * (Energy.mStar d / 4) : ℕ) ^ (1 - Price.beta) *
          (n : ℝ) ^ Price.beta + (3 * (Energy.mStar d / 4) : ℕ) :=
      splitPower_le_scaled n (3 * (Energy.mStar d / 4)) hk
    _ = Energy.bundleScale d * (4 / 3 : ℝ) ^ Price.delta *
          (n : ℝ) ^ Price.beta + ((3 * (Energy.mStar d / 4) : ℕ) : ℝ) := by
      rw [coefficient_threeQuarter d heven]

private theorem split_half_bound (d n : ℕ) (hd : 4 ≤ d) :
    splitPower n (Energy.mStar d / 2) ≤
      Energy.bundleScale d * (2 : ℝ) ^ Price.delta *
        (n : ℝ) ^ Price.beta + ((Energy.mStar d / 2 : ℕ) : ℝ) := by
  have hm : 0 < Energy.mStar d / 2 := by
    have hmR : (4 : ℝ) ≤ Energy.mStar d := by
      have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
      have hsquare : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((d : ℝ) - 2)]
      simp only [Energy.mStar, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      nlinarith [hsquare]
    have hmNat : 4 ≤ Energy.mStar d := by exact_mod_cast hmR
    omega
  calc
    splitPower n (Energy.mStar d / 2) ≤
        (Energy.mStar d / 2 : ℕ) ^ (1 - Price.beta) *
          (n : ℝ) ^ Price.beta + (Energy.mStar d / 2 : ℕ) :=
      splitPower_le_scaled n (Energy.mStar d / 2) hm
    _ = Energy.bundleScale d * (2 : ℝ) ^ Price.delta *
          (n : ℝ) ^ Price.beta + ((Energy.mStar d / 2 : ℕ) : ℝ) := by
      rw [coefficient_half d]

private theorem split_double_bound (d n : ℕ) (hd : 0 < d) :
    splitPower n (2 * Energy.mStar d) ≤
      Energy.bundleScale d * (1 / 2 : ℝ) ^ Price.delta *
        (n : ℝ) ^ Price.beta + ((2 * Energy.mStar d : ℕ) : ℝ) := by
  have hm : 0 < 2 * Energy.mStar d := by
    unfold Energy.mStar
    positivity
  calc
    splitPower n (2 * Energy.mStar d) ≤
        (2 * Energy.mStar d : ℕ) ^ (1 - Price.beta) *
          (n : ℝ) ^ Price.beta + (2 * Energy.mStar d : ℕ) :=
      splitPower_le_scaled n (2 * Energy.mStar d) hm
    _ = Energy.bundleScale d * (1 / 2 : ℝ) ^ Price.delta *
          (n : ℝ) ^ Price.beta + ((2 * Energy.mStar d : ℕ) : ℝ) := by
      rw [coefficient_double d]

private theorem splitPower_zero (k : ℕ) : splitPower 0 k = 0 := by
  have hb : Price.beta ≠ 0 := by linarith [beta_ge_one]
  simp [splitPower, balancedWidth, hb]

private theorem pair_slot_count (d : ℕ) (hd : 2 ∣ d) :
    3 * (Energy.mStar d / 4) + 3 * (Energy.mStar d / 4) +
      Energy.mStar d / 2 = 2 * Energy.mStar d := by
  have h4 := Nat.mul_div_cancel' (four_dvd_mStar d hd)
  have h2 := Nat.mul_div_cancel' (two_dvd_mStar d)
  omega

theorem high_stay_actual_bound (d a b v : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) :
    highStayActual d a b v ≤ Energy.bundleScale d * Energy.phiStayCost a b v +
      2 * (Energy.mStar d : ℝ) := by
  have h₁ := split_quarter_bound d (a - 24 * (min a b / v)) hd heven
  have h₂ := split_quarter_bound d (b - min a b / v) hd heven
  have h₃ := split_half_bound d (24 * (min a b / v)) hd
  have hc : ((3 * (Energy.mStar d / 4) : ℕ) : ℝ) +
      ((3 * (Energy.mStar d / 4) : ℕ) : ℝ) +
      ((Energy.mStar d / 2 : ℕ) : ℝ) = (2 * Energy.mStar d : ℝ) := by
    exact_mod_cast pair_slot_count d heven
  have hc' := hc
  norm_num [Nat.cast_mul] at hc'
  let t := min a b / v
  have h24min : 24 * t ≤ min a b := by
    calc
      24 * t ≤ v * t := Nat.mul_le_mul_right t hv
      _ = t * v := Nat.mul_comm _ _
      _ ≤ min a b := Nat.div_mul_le_self _ _
  have h24a : 24 * t ≤ a := h24min.trans (min_le_left _ _)
  have htb : t ≤ b := (Nat.div_le_self _ _).trans (min_le_right _ _)
  have hcast₁ : ((a - 24 * t : ℕ) : ℝ) = (a : ℝ) - 24 * t := by
    rw [Nat.cast_sub h24a, Nat.cast_mul]
    norm_num
  have hcast₂ : ((b - t : ℕ) : ℝ) = (b : ℝ) - t := by
    rw [Nat.cast_sub htb]
  unfold highStayActual Energy.phiStayCost
  calc
    splitPower (a - 24 * (min a b / v)) (3 * (Energy.mStar d / 4)) +
        splitPower (b - min a b / v) (3 * (Energy.mStar d / 4)) +
        splitPower (24 * (min a b / v)) (Energy.mStar d / 2) ≤
      (Energy.bundleScale d * (4 / 3 : ℝ) ^ Price.delta *
          ((a - 24 * (min a b / v) : ℕ) : ℝ) ^ Price.beta +
          ((3 * (Energy.mStar d / 4) : ℕ) : ℝ)) +
        (Energy.bundleScale d * (4 / 3 : ℝ) ^ Price.delta *
          ((b - min a b / v : ℕ) : ℝ) ^ Price.beta +
          ((3 * (Energy.mStar d / 4) : ℕ) : ℝ)) +
        (Energy.bundleScale d * (2 : ℝ) ^ Price.delta *
          ((24 * (min a b / v) : ℕ) : ℝ) ^ Price.beta +
          ((Energy.mStar d / 2 : ℕ) : ℝ)) := by
      exact add_le_add (add_le_add h₁ h₂) h₃
    _ = Energy.bundleScale d * Energy.phiStayCost a b v +
        2 * (Energy.mStar d : ℝ) := by
      unfold Energy.phiStayCost
      rw [hcast₁, hcast₂]
      simp [t, Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_left_comm]
      linear_combination hc'

theorem high_move_actual_bound (d a b : ℕ) (hd : 0 < d) :
    highMoveActual d a b ≤ Energy.bundleScale d * Energy.phiMoveCost a b +
      2 * (Energy.mStar d : ℝ) := by
  have h := split_double_bound d (a + b) hd
  unfold highMoveActual Energy.phiMoveCost
  calc
    splitPower (a + b) (2 * Energy.mStar d) ≤
        Energy.bundleScale d * (1 / 2 : ℝ) ^ Price.delta *
          ((a + b : ℕ) : ℝ) ^ Price.beta + ((2 * Energy.mStar d : ℕ) : ℝ) := h
    _ = Energy.bundleScale d * Energy.phiMoveCost a b +
          2 * (Energy.mStar d : ℝ) := by
      unfold Energy.phiMoveCost
      norm_num [Nat.cast_add, Nat.cast_mul]
      ring

theorem low_stay_actual_bound (d a b : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d) :
    lowStayActual d a b ≤ Energy.bundleScale d * Energy.psiStayCost a b +
      2 * (Energy.mStar d : ℝ) := by
  have h₁ := split_quarter_bound d a hd heven
  have h₂ := split_quarter_bound d b hd heven
  have h₃ := split_half_bound d 0 hd
  have hc : ((3 * (Energy.mStar d / 4) : ℕ) : ℝ) +
      ((3 * (Energy.mStar d / 4) : ℕ) : ℝ) +
      ((Energy.mStar d / 2 : ℕ) : ℝ) = (2 * Energy.mStar d : ℝ) := by
    exact_mod_cast pair_slot_count d heven
  have hc' := hc
  norm_num [Nat.cast_mul] at hc'
  have hb : Price.beta ≠ 0 := by linarith [beta_ge_one]
  unfold lowStayActual Energy.psiStayCost
  calc
    splitPower a (3 * (Energy.mStar d / 4)) + splitPower b (3 * (Energy.mStar d / 4)) +
        splitPower 0 (Energy.mStar d / 2) ≤
      (Energy.bundleScale d * (4 / 3 : ℝ) ^ Price.delta * (a : ℝ) ^ Price.beta +
          ((3 * (Energy.mStar d / 4) : ℕ) : ℝ)) +
        (Energy.bundleScale d * (4 / 3 : ℝ) ^ Price.delta * (b : ℝ) ^ Price.beta +
          ((3 * (Energy.mStar d / 4) : ℕ) : ℝ)) +
        (Energy.bundleScale d * (2 : ℝ) ^ Price.delta * (0 : ℝ) ^ Price.beta +
          ((Energy.mStar d / 2 : ℕ) : ℝ)) := by
      exact add_le_add (add_le_add h₁ h₂) h₃
    _ = Energy.bundleScale d * Energy.psiStayCost a b +
        2 * (Energy.mStar d : ℝ) := by
      unfold Energy.psiStayCost
      simp [Nat.cast_mul, Nat.cast_ofNat, mul_comm, hb]
      linear_combination hc'

theorem low_move_actual_bound (d a b v : ℕ) (hd : 0 < d) :
    lowMoveActual d a b v ≤ Energy.bundleScale d * Energy.psiMoveCost a b v +
      2 * (Energy.mStar d : ℝ) := by
  have h := split_double_bound d (a + b - min a b / v) hd
  unfold lowMoveActual Energy.psiMoveCost
  have hdiv : min a b / v ≤ a + b := (Nat.div_le_self _ _).trans (by omega)
  have hcast : ((a + b - min a b / v : ℕ) : ℝ) =
      (a : ℝ) + b - (min a b / v : ℕ) := by
    rw [Nat.cast_sub hdiv, Nat.cast_add]
  calc
    splitPower (a + b - min a b / v) (2 * Energy.mStar d) ≤
        Energy.bundleScale d * (1 / 2 : ℝ) ^ Price.delta *
          ((a + b - min a b / v : ℕ) : ℝ) ^ Price.beta +
          ((2 * Energy.mStar d : ℕ) : ℝ) := h
    _ = Energy.bundleScale d * Energy.psiMoveCost a b v +
          2 * (Energy.mStar d : ℝ) := by
      rw [hcast]
      unfold Energy.psiMoveCost
      norm_num [Nat.cast_add, Nat.cast_mul]
      ring

set_option maxRecDepth 8192 in
theorem high_average_actual_bound (d a b v : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    highAverageActual d a b v ≤
      Energy.bundleScale d *
        (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) +
        2 * (Energy.mStar d : ℝ) := by
  have hs := high_stay_actual_bound d a b v hd heven hv
  have hm := high_move_actual_bound d a b (by omega)
  have hp := (Energy.block_price_bounds a b v hv hv').1
  have hscale := Energy.bundleScale_nonneg d
  unfold highAverageActual
  calc
    (highStayActual d a b v + highMoveActual d a b) / 2 ≤
        (Energy.bundleScale d * Energy.phiStayCost a b v +
          2 * (Energy.mStar d : ℝ) +
        (Energy.bundleScale d * Energy.phiMoveCost a b +
          2 * (Energy.mStar d : ℝ))) / 2 := by linarith
    _ = Energy.bundleScale d * Energy.phiAverage a b v +
          2 * (Energy.mStar d : ℝ) := by
      unfold Energy.phiAverage
      ring
    _ ≤ Energy.bundleScale d *
          (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) +
          2 * (Energy.mStar d : ℝ) := by
      have hscaled : Energy.bundleScale d * Energy.phiAverage a b v ≤
          Energy.bundleScale d *
            (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) :=
        mul_le_mul_of_nonneg_left hp hscale
      nlinarith [hscaled]

set_option maxRecDepth 8192 in
theorem low_average_actual_bound (d a b v : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    lowAverageActual d a b v ≤
      Energy.bundleScale d *
        (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) +
        2 * (Energy.mStar d : ℝ) := by
  have hs := low_stay_actual_bound d a b hd heven
  have hm := low_move_actual_bound d a b v (by omega)
  have hp := (Energy.block_price_bounds a b v hv hv').2
  have hscale := Energy.bundleScale_nonneg d
  unfold lowAverageActual
  calc
    (lowStayActual d a b + lowMoveActual d a b v) / 2 ≤
        (Energy.bundleScale d * Energy.psiStayCost a b +
          2 * (Energy.mStar d : ℝ) +
        (Energy.bundleScale d * Energy.psiMoveCost a b v +
          2 * (Energy.mStar d : ℝ))) / 2 := by linarith
    _ = Energy.bundleScale d * Energy.psiAverage a b v +
          2 * (Energy.mStar d : ℝ) := by
      unfold Energy.psiAverage
      ring
    _ ≤ Energy.bundleScale d *
          (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) +
          2 * (Energy.mStar d : ℝ) := by
      have hscaled : Energy.bundleScale d * Energy.psiAverage a b v ≤
          Energy.bundleScale d *
            (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) :=
        mul_le_mul_of_nonneg_left hp hscale
      nlinarith [hscaled]

theorem selected_high_actual_bound (d a b v : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    selectedHighActual d a b v ≤
      Energy.bundleScale d *
        (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) +
        2 * (Energy.mStar d : ℝ) := by
  exact (Energy.min_le_average _ _).trans
    (high_average_actual_bound d a b v hd heven hv hv')

theorem selected_low_actual_bound (d a b v : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    selectedLowActual d a b v ≤
      Energy.bundleScale d *
        (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) +
        2 * (Energy.mStar d : ℝ) := by
  exact (Energy.min_le_average _ _).trans
    (low_average_actual_bound d a b v hd heven hv hv')

def selectedActual (high : Bool) (d a b v : ℕ) : ℝ :=
  if high then selectedHighActual d a b v else selectedLowActual d a b v

set_option maxRecDepth 8192 in
theorem selected_actual_bound (high : Bool) (d a b v : ℕ)
    (hd : 4 ≤ d) (heven : 2 ∣ d) (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    selectedActual high d a b v ≤
      Energy.bundleScale d *
        (Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) + (2 : ℝ) ^ 60) +
        2 * (Energy.mStar d : ℝ) := by
  cases high
  · exact selected_low_actual_bound d a b v hd heven hv hv'
  · exact selected_high_actual_bound d a b v hd heven hv hv'

set_option maxRecDepth 8192 in
theorem finite_actual_pair_contraction {K : Type*} [Fintype K]
    (d v : ℕ) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (high : K → Bool)
    (a b : K → ℕ) (mono diagonal diagonalAverage err : ℝ)
    (hDiagonal : 0 ≤ diagonal) (herr : 0 ≤ err)
    (hDiagonalAverage : diagonalAverage ≤ diagonal / 2)
    (hBalanced : (mono + diagonal +
        ∑ k, Energy.bundleScale d * Energy.oldBlockCost (a k) (b k)) / 2 ≤
      diagonal + ∑ k, Energy.bundleScale d * Energy.oldBlockCost (a k) (b k) + err) :
    mono + diagonalAverage + ∑ k, selectedActual (high k) d (a k) (b k) v ≤
      Price.rho * (mono + diagonal +
        ∑ k, Energy.bundleScale d * Energy.oldBlockCost (a k) (b k)) + err +
        (Fintype.card K : ℝ) *
          (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ)) := by
  apply Energy.finite_balanced_contraction mono diagonal
    (fun k => Energy.bundleScale d * Energy.oldBlockCost (a k) (b k))
    (fun k => selectedActual (high k) d (a k) (b k) v)
    diagonalAverage err
    (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ))
  · exact hDiagonal
  · exact herr
  · exact hDiagonalAverage
  · intro k
    have hp := selected_actual_bound (high k) d (a k) (b k) v hd heven hv hv'
    calc
      selectedActual (high k) d (a k) (b k) v ≤
          Energy.bundleScale d *
            (Price.xi * ((a k : ℝ) ^ Price.beta + (b k : ℝ) ^ Price.beta) +
              (2 : ℝ) ^ 60) + 2 * (Energy.mStar d : ℝ) := hp
      _ = Price.xi * (Energy.bundleScale d * Energy.oldBlockCost (a k) (b k)) +
            (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ)) := by
        unfold Energy.oldBlockCost
        ring
  · exact hBalanced

end

end SuperlinearMcsp.SlotPrice
