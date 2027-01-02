/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Walsh
import SuperlinearMcsp.Nearest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform linearity from nearest representatives and XOR tests

This module isolates the finite averaging argument in §5.2. The hypotheses
expose the two and three mask XOR estimates, and the conclusion supplies the
same row notation as the rounding module.
-/

open scoped BigOperators

namespace SuperlinearMcsp.Linearity

abbrev V (n : Nat) := Fin n → ZMod 2

def distance {n : Nat} (x y : V n) : Nat :=
  ∑ i : Fin n, if x i ≠ y i then 1 else 0

def weight {n : Nat} (x : V n) : Nat := distance x 0

def linearMap {n : Nat} (rows : Fin n → V n) (x : V n) : V n :=
  fun i => Walsh.pairing (rows i) x

noncomputable def average {n : Nat} (f : V n → ℝ) : ℝ :=
  (∑ s : V n, f s) / (2 : ℝ) ^ n

noncomputable def pairAverage {n : Nat} (f : V n → V n → ℝ) : ℝ :=
  (∑ s : V n, ∑ t : V n, f s t) / ((2 : ℝ) ^ n) ^ 2

def nearestError {n : Nat} (x : V n → V n) (s : V n) : Nat := distance s (x s)

def twoXorsBound {n : Nat} (M : V n → V n → Prop) (δ : ℝ) : Prop :=
  ∀ b₁ c₁ b₂ c₂, M b₁ c₁ → M b₂ c₂ →
    |(weight (b₁ + b₂) : ℝ) - (weight (c₁ + c₂) : ℝ)| ≤ 256 * δ * n

def threeXorsBound {n : Nat} (M : V n → V n → Prop) (δ : ℝ) : Prop :=
  ∀ b₁ c₁ b₂ c₂ b₃ c₃, M b₁ c₁ → M b₂ c₂ → M b₃ c₃ →
    |(weight (b₁ + b₂ + b₃) : ℝ) - (weight (c₁ + c₂ + c₃) : ℝ)| ≤ 256 * δ * n

lemma card_V (n : Nat) : Fintype.card (V n) = 2 ^ n := by simp [V]

lemma sum_constant (n : Nat) (c : ℝ) :
    (∑ _s : V n, c) = (2 : ℝ) ^ n * c := by
  simp [Finset.sum_const, nsmul_eq_mul]

lemma pair_sum_left {n : Nat} (f : V n → ℝ) :
    (∑ s : V n, ∑ _t : V n, f s) = (2 : ℝ) ^ n * ∑ s : V n, f s := by
  calc
    (∑ s : V n, ∑ t : V n, f s) = ∑ s : V n, (2 : ℝ) ^ n * f s := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [sum_constant]
    _ = (2 : ℝ) ^ n * ∑ s : V n, f s := by
      simpa using (Finset.mul_sum (Finset.univ : Finset (V n)) f ((2 : ℝ) ^ n)).symm

lemma pair_sum_right {n : Nat} (f : V n → ℝ) :
    (∑ _s : V n, ∑ t : V n, f t) = (2 : ℝ) ^ n * ∑ t : V n, f t := by
  rw [Finset.sum_comm]
  exact pair_sum_left f

def translate {n : Nat} (s : V n) : V n ≃ V n where
  toFun t := s + t
  invFun t := s + t
  left_inv t := by
    change s + (s + t) = t
    rw [← add_assoc, Walsh.add_self, zero_add]
  right_inv t := by
    change s + (s + t) = t
    rw [← add_assoc, Walsh.add_self, zero_add]

lemma sum_translate {n : Nat} (s : V n) (f : V n → ℝ) :
    (∑ t : V n, f (s + t)) = ∑ t : V n, f t := by
  simpa [translate] using (translate s).sum_comp f

lemma pair_sum_shift {n : Nat} (f : V n → ℝ) :
    (∑ s : V n, ∑ t : V n, f (s + t)) = (2 : ℝ) ^ n * ∑ t : V n, f t := by
  calc
    (∑ s : V n, ∑ t : V n, f (s + t)) = ∑ s : V n, ∑ t : V n, f t := by
      apply Finset.sum_congr rfl
      intro s hs
      exact sum_translate s f
    _ = (2 : ℝ) ^ n * ∑ t : V n, f t := pair_sum_right f

lemma pairAverage_left {n : Nat} (f : V n → ℝ) :
    pairAverage (fun s _ => f s) = average f := by
  unfold pairAverage average
  rw [pair_sum_left]
  have hN : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hN]

lemma pairAverage_right {n : Nat} (f : V n → ℝ) :
    pairAverage (fun _ t => f t) = average f := by
  unfold pairAverage average
  rw [pair_sum_right]
  have hN : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hN]

lemma pairAverage_shift {n : Nat} (f : V n → ℝ) :
    pairAverage (fun s t => f (s + t)) = average f := by
  unfold pairAverage average
  rw [pair_sum_shift]
  have hN : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hN]

lemma pairAverage_add {n : Nat} (f g : V n → V n → ℝ) :
    pairAverage (fun s t => f s t + g s t) = pairAverage f + pairAverage g := by
  unfold pairAverage
  rw [← add_div]
  congr 1
  simp_rw [Finset.sum_add_distrib]

lemma average_add {n : Nat} (f g : V n → ℝ) :
    average (fun s => f s + g s) = average f + average g := by
  unfold average
  rw [Finset.sum_add_distrib, add_div]

lemma average_const {n : Nat} (c : ℝ) : average (fun _ : V n => c) = c := by
  unfold average
  rw [sum_constant]
  have hN : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hN]

lemma average_shift {n : Nat} (b : V n) (f : V n → ℝ) :
    average (fun s => f (s + b)) = average f := by
  unfold average
  have hsum : (∑ s : V n, f (s + b)) = ∑ s : V n, f s := by
    simpa [add_comm] using sum_translate b f
  rw [hsum]

lemma average_mono {n : Nat} {f g : V n → ℝ} (h : ∀ s, f s ≤ g s) :
    average f ≤ average g := by
  unfold average
  apply (div_le_div_iff_of_pos_right (pow_pos (by norm_num) _)).2
  apply Finset.sum_le_sum
  intro s hs
  exact h s

lemma pairAverage_const {n : Nat} (c : ℝ) :
    pairAverage (fun _ _ : V n => c) = c := by
  unfold pairAverage
  rw [pair_sum_left, sum_constant]
  have hN : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hN]

lemma pairAverage_mono {n : Nat} {f g : V n → V n → ℝ}
    (h : ∀ s t, f s t ≤ g s t) : pairAverage f ≤ pairAverage g := by
  unfold pairAverage
  apply (div_le_div_iff_of_pos_right (sq_pos_of_pos (pow_pos (by norm_num) _))).2
  apply Finset.sum_le_sum
  intro s hs
  apply Finset.sum_le_sum
  intro t ht
  exact h s t

lemma pairAverage_three_terms {n : Nat} (f : V n → ℝ) :
    pairAverage (fun s t => f s + f t + f (s + t)) = 3 * average f := by
  calc
    pairAverage (fun s t => f s + f t + f (s + t)) =
        pairAverage (fun s t => f s) + pairAverage (fun s t => f t) +
          pairAverage (fun s t => f (s + t)) := by
      simp_rw [pairAverage_add]
    _ = 3 * average f := by
      rw [pairAverage_left, pairAverage_right, pairAverage_shift]
      ring

lemma linearMap_add {n : Nat} (rows : Fin n → V n) (x y : V n) :
    linearMap rows (x + y) = linearMap rows x + linearMap rows y := by
  funext i
  exact Walsh.pairing_add_right (rows i) x y

lemma distance_comm {n : Nat} (x y : V n) : distance x y = distance y x := by
  simp [distance, ne_comm]

lemma distance_triangle {n : Nat} (x y z : V n) :
    distance x z ≤ distance x y + distance y z := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hxz : x i = z i
  · simp [hxz]
  · have hxz' : x i ≠ z i := hxz
    simp [hxz']
    by_cases hxy : x i = y i
    · have hyz : y i ≠ z i := by
        intro hyz
        exact hxz (hxy.trans hyz)
      simp [hxy, hyz]
    · simp [hxy]

lemma distance_add_right {n : Nat} (x y z : V n) :
    distance (x + z) (y + z) = distance x y := by
  unfold distance
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : x i = y i
  · simp [h]
  · have h' : x i + z i ≠ y i + z i := by
      intro hz
      exact h (add_right_cancel hz)
    simp [h, h']

lemma distance_add_bound {n : Nat} (x y u v : V n) :
    distance (x + y) (u + v) ≤ distance x u + distance y v := by
  have hsecond : distance (u + y) (u + v) = distance y v := by
    simpa [add_comm] using distance_add_right y v u
  calc
    distance (x + y) (u + v) ≤ distance (x + y) (u + y) + distance (u + y) (u + v) :=
      distance_triangle _ _ _
    _ = distance x u + distance y v := by rw [distance_add_right, hsecond]

lemma weight_add_eq_distance {n : Nat} (x y : V n) : weight (x + y) = distance x y := by
  unfold weight distance
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : x i = y i
  · simp [h, ZModModule.add_self]
  · have hnz : x i + y i ≠ 0 := by
      intro hz
      exact h ((Walsh.zmod_add_eq_zero_iff_eq _ _).mp hz).symm
    simp [h, hnz]

lemma weight_add_le {n : Nat} (x y : V n) :
    weight (x + y) ≤ weight x + weight y := by
  have htrans : distance (x + y) x = distance y 0 := by
    simpa [add_comm] using distance_add_right y 0 x
  calc
    weight (x + y) = distance (x + y) 0 := rfl
    _ ≤ distance (x + y) x + distance x 0 := distance_triangle _ _ _
    _ = weight y + weight x := by rw [htrans]; rfl
    _ = weight x + weight y := Nat.add_comm _ _

lemma weight_diff_le_distance {n : Nat} (x y : V n) :
    |(weight x : ℝ) - weight y| ≤ distance x y := by
  have hxyNat : weight x ≤ distance x y + weight y := by
    simpa [weight] using distance_triangle x y 0
  have hyxNat : weight y ≤ distance x y + weight x := by
    simpa [weight, distance_comm] using distance_triangle y x 0
  have hxyCast : (weight x : ℝ) ≤ distance x y + weight y := by exact_mod_cast hxyNat
  have hyxCast : (weight y : ℝ) ≤ distance x y + weight x := by exact_mod_cast hyxNat
  have hxy : (weight x : ℝ) - weight y ≤ distance x y := by
    linarith
  have hyx : (weight y : ℝ) - weight x ≤ distance x y := by
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma abs_sub_three_le (a b c d : ℝ) :
    |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  calc
    |a - d| = |(a - b) + ((b - c) + (c - d))| := by congr 1; ring
    _ ≤ |a - b| + |(b - c) + (c - d)| := abs_add_le _ _
    _ ≤ |a - b| + (|b - c| + |c - d|) := by
      simpa [add_assoc] using (add_le_add_right (abs_add_le (b - c) (c - d)) |a - b|)
    _ = |a - b| + |b - c| + |c - d| := by ring

lemma hammingDistance_eq_distance {n : Nat} (x y : V n) :
    Walsh.hammingDistance x y = distance x y := by
  simp [Walsh.hammingDistance, distance, Finset.card_filter]

lemma linearMap_eq_walsh {n : Nat} (rows : Fin n → V n) (x : V n) :
    linearMap rows x = Walsh.linearVector rows x := rfl

lemma hammingErrorCount_eq_distances {n : Nat} (g : V n → V n) (rows : Fin n → V n) :
    Walsh.hammingErrorCount g rows =
      ∑ s : V n, distance (g s) (linearMap rows s) := by
  unfold Walsh.hammingErrorCount
  apply Finset.sum_congr rfl
  intro s hs
  rw [hammingDistance_eq_distance, linearMap_eq_walsh]

lemma hammingDefectCount_eq_distances {n : Nat} (g : V n → V n) :
    Walsh.hammingDefectCount g =
      ∑ s : V n, ∑ t : V n, distance (g (s + t)) (g s + g t) := by
  classical
  unfold Walsh.hammingDefectCount
  calc
    (∑ p : V n × V n, Walsh.hammingDistance (g (p.1 + p.2)) (g p.1 + g p.2)) =
        ∑ p : V n × V n, distance (g (p.1 + p.2)) (g p.1 + g p.2) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hammingDistance_eq_distance _ _
    _ = ∑ s : V n, ∑ t : V n, distance (g (s + t)) (g s + g t) := by
      simpa using Fintype.sum_prod_type
        (fun p : V n × V n => distance (g (p.1 + p.2)) (g p.1 + g p.2))

theorem average_linear_error_le_add_defect {n : Nat} (g : V n → V n) :
    ∃ rows : Fin n → V n,
      average (fun s => (distance (g s) (linearMap rows s) : ℝ)) ≤
        pairAverage (fun s t => (distance (g (s + t)) (g s + g t) : ℝ)) := by
  obtain ⟨rows, hcounts⟩ := Walsh.vector_blr_soundness g
  have hcountsR : (Fintype.card (V n) : ℝ) *
      ∑ s : V n, (distance (g s) (linearMap rows s) : ℝ) ≤
      ∑ s : V n, ∑ t : V n, (distance (g (s + t)) (g s + g t) : ℝ) := by
    have hc : (Fintype.card (V n) : ℝ) *
        (Walsh.hammingErrorCount g rows : ℝ) ≤ (Walsh.hammingDefectCount g : ℝ) := by
      exact_mod_cast hcounts
    have herrCast : (Walsh.hammingErrorCount g rows : ℝ) =
        ∑ s : V n, (distance (g s) (linearMap rows s) : ℝ) := by
      exact_mod_cast hammingErrorCount_eq_distances g rows
    have hdefCast : (Walsh.hammingDefectCount g : ℝ) =
        ∑ s : V n, ∑ t : V n, (distance (g (s + t)) (g s + g t) : ℝ) := by
      exact_mod_cast hammingDefectCount_eq_distances g
    rw [herrCast, hdefCast] at hc
    exact hc
  have hN : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
  have hcard : (Fintype.card (V n) : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast card_V n
  refine ⟨rows, ?_⟩
  unfold average pairAverage
  rw [hcard] at hcountsR
  apply (div_le_div_iff₀ hN (sq_pos_of_pos hN)).2
  have hmul := mul_le_mul_of_nonneg_right hcountsR (le_of_lt hN)
  nlinarith [hmul]

lemma nearest_xor_weight_le {n : Nat} (x : V n → V n) (s t : V n) :
    weight (x s + x t + x (s + t)) ≤
      nearestError x s + nearestError x t + nearestError x (s + t) := by
  calc
    weight (x s + x t + x (s + t)) = distance (x s + x t) (x (s + t)) :=
      weight_add_eq_distance _ _
    _ ≤ distance (x s + x t) (s + t) + distance (s + t) (x (s + t)) :=
      distance_triangle _ _ _
    _ ≤ distance (x s) s + distance (x t) t + distance (s + t) (x (s + t)) := by
      exact Nat.add_le_add_right (distance_add_bound _ _ _ _) _
    _ = nearestError x s + nearestError x t + nearestError x (s + t) := by
      simp [nearestError, distance_comm]

lemma nearest_two_mask_weight_le {n : Nat} (x : V n → V n) (s b : V n) :
    weight (b + x s + x (s + b)) ≤ nearestError x s + nearestError x (s + b) := by
  have hss : s + s = 0 := Walsh.add_self s
  have hdecomp : b + x s + x (s + b) = (x s + s) + (x (s + b) + (s + b)) := by
    calc
      b + x s + x (s + b) = x s + x (s + b) + b := by ac_rfl
      _ = x s + x (s + b) + (s + s + b) := by rw [hss]; simp
      _ = (x s + s) + (x (s + b) + (s + b)) := by ac_rfl
  calc
    weight (b + x s + x (s + b)) =
        weight ((x s + s) + (x (s + b) + (s + b))) := by rw [hdecomp]
    _ ≤ weight (x s + s) + weight (x (s + b) + (s + b)) := weight_add_le _ _
    _ = nearestError x s + nearestError x (s + b) := by
      simp [nearestError, weight_add_eq_distance, distance_comm]

lemma add_defect_pointwise {n : Nat} (M : V n → V n → Prop) (δ : ℝ)
    (x g : V n → V n) (hxM : ∀ s, M (x s) (g s))
    (hxor : threeXorsBound M δ) (s t : V n) :
    (distance (g (s + t)) (g s + g t) : ℝ) ≤
      (nearestError x s : ℝ) + nearestError x t + nearestError x (s + t) +
        256 * δ * n := by
  have hdist : distance (g (s + t)) (g s + g t) =
      weight (g s + g t + g (s + t)) := by
    rw [distance_comm]
    exact (weight_add_eq_distance (g s + g t) (g (s + t))).symm
  have hxors := hxor (x s) (g s) (x t) (g t) (x (s + t)) (g (s + t))
    (hxM s) (hxM t) (hxM (s + t))
  have hweight : (weight (g s + g t + g (s + t)) : ℝ) ≤
      (weight (x s + x t + x (s + t)) : ℝ) + 256 * δ * n := by
    have h := abs_le.mp hxors
    linarith
  have hxweight : (weight (x s + x t + x (s + t)) : ℝ) ≤
      (nearestError x s : ℝ) + nearestError x t + nearestError x (s + t) := by
    exact_mod_cast nearest_xor_weight_le x s t
  rw [hdist]
  linarith

lemma average_add_defect_bound {n : Nat} (M : V n → V n → Prop) (δ : ℝ)
    (x g : V n → V n) (hxM : ∀ s, M (x s) (g s))
    (hnear : average (fun s => (nearestError x s : ℝ)) ≤ δ * n)
    (hxor : threeXorsBound M δ) :
    pairAverage (fun s t => (distance (g (s + t)) (g s + g t) : ℝ)) ≤ 259 * δ * n := by
  have hpoint : ∀ s t : V n,
      (distance (g (s + t)) (g s + g t) : ℝ) ≤
        (nearestError x s : ℝ) + nearestError x t + nearestError x (s + t) +
          256 * δ * n := by
    intro s t
    exact add_defect_pointwise M δ x g hxM hxor s t
  have hmono := pairAverage_mono hpoint
  have hrewrite :
      pairAverage (fun s t =>
        (nearestError x s : ℝ) + nearestError x t + nearestError x (s + t) +
          256 * δ * n) =
        3 * average (fun s => (nearestError x s : ℝ)) + 256 * δ * n := by
    rw [pairAverage_add, pairAverage_add, pairAverage_add]
    rw [pairAverage_left (fun s => (nearestError x s : ℝ))]
    rw [pairAverage_right (fun s => (nearestError x s : ℝ))]
    rw [pairAverage_shift (fun s => (nearestError x s : ℝ))]
    rw [pairAverage_const (256 * δ * n)]
    ring
  rw [hrewrite] at hmono
  linarith

lemma mask_pointwise_bound {n : Nat} (M : V n → V n → Prop) (δ : ℝ)
    (x g : V n → V n) (rows : Fin n → V n) (hxM : ∀ s, M (x s) (g s))
    (hxor : threeXorsBound M δ) (b c s : V n) (hbc : M b c) :
    (distance (linearMap rows b) c : ℝ) ≤
      (nearestError x s : ℝ) + nearestError x (s + b) + 256 * δ * n +
        distance (g s) (linearMap rows s) +
          distance (g (s + b)) (linearMap rows (s + b)) := by
  have hadd : linearMap rows s + linearMap rows (s + b) = linearMap rows b := by
    have hs : s + (s + b) = b := by rw [← add_assoc, Walsh.add_self, zero_add]
    rw [← linearMap_add, hs]
  have hlinDist : distance (linearMap rows b) (g s + g (s + b)) ≤
      distance (g s) (linearMap rows s) +
        distance (g (s + b)) (linearMap rows (s + b)) := by
    rw [← hadd, distance_comm]
    exact distance_add_bound _ _ _ _
  have hmaskEq : distance (g s + g (s + b)) c = weight (c + g s + g (s + b)) := by
    rw [distance_comm]
    simpa [add_assoc] using (weight_add_eq_distance c (g s + g (s + b))).symm
  have hxors := hxor b c (x s) (g s) (x (s + b)) (g (s + b))
    hbc (hxM s) (hxM (s + b))
  have hmaskWeight : (weight (c + g s + g (s + b)) : ℝ) ≤
      (nearestError x s : ℝ) + nearestError x (s + b) + 256 * δ * n := by
    have hbound := nearest_two_mask_weight_le x s b
    have hreal : (weight (b + x s + x (s + b)) : ℝ) ≤
        (nearestError x s : ℝ) + nearestError x (s + b) := by exact_mod_cast hbound
    have habs := abs_le.mp hxors
    linarith
  have hmaskDist : (distance (g s + g (s + b)) c : ℝ) ≤
      (nearestError x s : ℝ) + nearestError x (s + b) + 256 * δ * n := by
    rw [hmaskEq]
    exact hmaskWeight
  have hfirst : (distance (linearMap rows b) (g s + g (s + b)) : ℝ) ≤
      distance (g s) (linearMap rows s) +
        distance (g (s + b)) (linearMap rows (s + b)) := by exact_mod_cast hlinDist
  have htriangle := distance_triangle (linearMap rows b) (g s + g (s + b)) c
  have htriangleR : (distance (linearMap rows b) c : ℝ) ≤
      distance (linearMap rows b) (g s + g (s + b)) +
        distance (g s + g (s + b)) c := by exact_mod_cast htriangle
  calc
    (distance (linearMap rows b) c : ℝ) ≤
        distance (linearMap rows b) (g s + g (s + b)) +
          distance (g s + g (s + b)) c := htriangleR
    _ ≤ (nearestError x s : ℝ) + nearestError x (s + b) + 256 * δ * n +
          distance (g s) (linearMap rows s) +
            distance (g (s + b)) (linearMap rows (s + b)) := by
      linarith

lemma mask_distance_bound {n : Nat} (M : V n → V n → Prop) (δ : ℝ)
    (x g : V n → V n) (rows : Fin n → V n) (hxM : ∀ s, M (x s) (g s))
    (hnear : average (fun s => (nearestError x s : ℝ)) ≤ δ * n)
    (hlinear : average (fun s => (distance (g s) (linearMap rows s) : ℝ)) ≤ 259 * δ * n)
    (hxor : threeXorsBound M δ) :
    ∀ b c, M b c → (distance (linearMap rows b) c : ℝ) ≤ 776 * δ * n := by
  intro b c hbc
  have hpoint : ∀ s : V n,
      (distance (linearMap rows b) c : ℝ) ≤
        (nearestError x s : ℝ) + nearestError x (s + b) + 256 * δ * n +
          distance (g s) (linearMap rows s) +
            distance (g (s + b)) (linearMap rows (s + b)) := by
    intro s
    exact mask_pointwise_bound M δ x g rows hxM hxor b c s hbc
  have havg := average_mono hpoint
  have hrewrite :
      average (fun s =>
        (nearestError x s : ℝ) + nearestError x (s + b) + 256 * δ * n +
          distance (g s) (linearMap rows s) +
            distance (g (s + b)) (linearMap rows (s + b))) =
        average (fun s => (nearestError x s : ℝ)) +
          average (fun s => (nearestError x (s + b) : ℝ)) + 256 * δ * n +
            average (fun s => (distance (g s) (linearMap rows s) : ℝ)) +
              average (fun s =>
                (distance (g (s + b)) (linearMap rows (s + b)) : ℝ)) := by
    rw [average_add, average_add, average_add, average_add]
    rw [average_shift b (fun s => (nearestError x s : ℝ))]
    rw [average_shift b (fun s => (distance (g s) (linearMap rows s) : ℝ))]
    rw [average_const]
  rw [hrewrite] at havg
  have hshift : average (fun s =>
      (distance (g (s + b)) (linearMap rows (s + b)) : ℝ)) =
        average (fun s => (distance (g s) (linearMap rows s) : ℝ)) :=
    average_shift b (fun s => (distance (g s) (linearMap rows s) : ℝ))
  rw [average_shift b (fun s => (nearestError x s : ℝ)), hshift] at havg
  rw [average_const] at havg
  linarith

lemma weight_pointwise_bound {n : Nat} (M : V n → V n → Prop) (δ : ℝ)
    (x g : V n → V n) (rows : Fin n → V n) (hxM : ∀ s, M (x s) (g s))
    (hxor : twoXorsBound M δ) (q s : V n) :
    |(weight (linearMap rows q) : ℝ) - weight q| ≤
      (nearestError x s : ℝ) + nearestError x (s + q) + 256 * δ * n +
        distance (g s) (linearMap rows s) +
          distance (g (s + q)) (linearMap rows (s + q)) := by
  have hsum : s + (s + q) = q := by
    rw [← add_assoc, Walsh.add_self, zero_add]
  have hxDistNat : distance (x s + x (s + q)) q ≤
      nearestError x s + nearestError x (s + q) := by
    calc
      distance (x s + x (s + q)) q =
          distance (x s + x (s + q)) (s + (s + q)) := by rw [hsum]
      _ ≤
          distance (x s) s + distance (x (s + q)) (s + q) :=
        distance_add_bound _ _ _ _
      _ = nearestError x s + nearestError x (s + q) := by
        simp [nearestError, distance_comm]
  have hxDist : (distance (x s + x (s + q)) q : ℝ) ≤
      (nearestError x s : ℝ) + nearestError x (s + q) := by
    exact_mod_cast hxDistNat
  have haddLin : linearMap rows s + linearMap rows (s + q) = linearMap rows q := by
    rw [← linearMap_add, hsum]
  have hgDistNat : distance (linearMap rows q) (g s + g (s + q)) ≤
      distance (g s) (linearMap rows s) +
        distance (g (s + q)) (linearMap rows (s + q)) := by
    rw [← haddLin, distance_comm]
    exact distance_add_bound _ _ _ _
  have hgDist : (distance (linearMap rows q) (g s + g (s + q)) : ℝ) ≤
      distance (g s) (linearMap rows s) +
        distance (g (s + q)) (linearMap rows (s + q)) := by
    exact_mod_cast hgDistNat
  have hxors := hxor (x s) (g s) (x (s + q)) (g (s + q))
    (hxM s) (hxM (s + q))
  have hweightXor :
      |(weight (x s + x (s + q)) : ℝ) - weight (g s + g (s + q))| ≤
        256 * δ * n := hxors
  have hnearWeight := weight_diff_le_distance (x s + x (s + q)) q
  have hnearWeightR :
      |(weight (x s + x (s + q) : V n) : ℝ) - weight q| ≤
        (nearestError x s : ℝ) + nearestError x (s + q) := by
    exact le_trans hnearWeight hxDist
  have hlinWeight := weight_diff_le_distance (linearMap rows q) (g s + g (s + q))
  have hlinWeightR :
      |(weight (linearMap rows q) : ℝ) - weight (g s + g (s + q))| ≤
        distance (g s) (linearMap rows s) +
          distance (g (s + q)) (linearMap rows (s + q)) := by
    exact le_trans hlinWeight hgDist
  have hxors' :
      |(weight (g s + g (s + q) : V n) : ℝ) -
          weight (x s + x (s + q) : V n)| ≤ 256 * δ * n := by
    simpa [abs_sub_comm] using hweightXor
  calc
    |(weight (linearMap rows q) : ℝ) - weight q| ≤
        |(weight (linearMap rows q) : ℝ) - weight (g s + g (s + q))| +
          |(weight (g s + g (s + q) : V n) : ℝ) -
            weight (x s + x (s + q))| +
          |(weight (x s + x (s + q) : V n) : ℝ) - weight q| :=
      abs_sub_three_le _ _ _ _
    _ ≤ distance (g s) (linearMap rows s) +
          distance (g (s + q)) (linearMap rows (s + q)) +
          256 * δ * n +
          ((nearestError x s : ℝ) + nearestError x (s + q)) := by linarith
    _ = (nearestError x s : ℝ) + nearestError x (s + q) + 256 * δ * n +
          distance (g s) (linearMap rows s) +
            distance (g (s + q)) (linearMap rows (s + q)) := by ring

lemma weight_distance_bound {n : Nat} (M : V n → V n → Prop) (δ : ℝ)
    (x g : V n → V n) (rows : Fin n → V n) (hxM : ∀ s, M (x s) (g s))
    (hnear : average (fun s => (nearestError x s : ℝ)) ≤ δ * n)
    (hlinear : average (fun s => (distance (g s) (linearMap rows s) : ℝ)) ≤ 259 * δ * n)
    (hxor : twoXorsBound M δ) :
    ∀ q, |(weight (linearMap rows q) : ℝ) - weight q| ≤ 776 * δ * n := by
  intro q
  have hpoint : ∀ s : V n,
      |(weight (linearMap rows q) : ℝ) - weight q| ≤
        (nearestError x s : ℝ) + nearestError x (s + q) + 256 * δ * n +
          distance (g s) (linearMap rows s) +
            distance (g (s + q)) (linearMap rows (s + q)) := by
    intro s
    exact weight_pointwise_bound M δ x g rows hxM hxor q s
  have havg := average_mono hpoint
  have hrewrite :
      average (fun s =>
        (nearestError x s : ℝ) + nearestError x (s + q) + 256 * δ * n +
          distance (g s) (linearMap rows s) +
            distance (g (s + q)) (linearMap rows (s + q))) =
        average (fun s => (nearestError x s : ℝ)) +
          average (fun s => (nearestError x (s + q) : ℝ)) + 256 * δ * n +
            average (fun s => (distance (g s) (linearMap rows s) : ℝ)) +
              average (fun s =>
                (distance (g (s + q)) (linearMap rows (s + q)) : ℝ)) := by
    rw [average_add, average_add, average_add, average_add]
    rw [average_shift q (fun s => (nearestError x s : ℝ))]
    rw [average_shift q (fun s => (distance (g s) (linearMap rows s) : ℝ))]
    rw [average_const]
  rw [hrewrite] at havg
  have hshiftE := average_shift q (fun s => (nearestError x s : ℝ))
  have hshiftL := average_shift q (fun s =>
    (distance (g s) (linearMap rows s) : ℝ))
  rw [hshiftE, hshiftL] at havg
  rw [average_const] at havg
  linarith

theorem nearest_xor_linearization {n : Nat} (M : V n → V n → Prop) (δ : ℝ)
    (x g : V n → V n) (hxM : ∀ s, M (x s) (g s))
    (hnear : average (fun s => (nearestError x s : ℝ)) ≤ δ * n)
    (htwo : twoXorsBound M δ) (hthree : threeXorsBound M δ) :
    ∃ rows : Fin n → V n,
      (∀ b c, M b c →
        (distance (linearMap rows b) c : ℝ) ≤ (2 ^ 12 : ℝ) * δ * n) ∧
      ∀ q, |(weight (linearMap rows q) : ℝ) - weight q| ≤ (2 ^ 12 : ℝ) * δ * n := by
  obtain ⟨rows, hlinear⟩ := average_linear_error_le_add_defect g
  have hdefect := average_add_defect_bound M δ x g hxM hnear hthree
  have hlinearBound : average (fun s => (distance (g s) (linearMap rows s) : ℝ)) ≤
      259 * δ * n := le_trans hlinear hdefect
  have hmask := mask_distance_bound M δ x g rows hxM hnear hlinearBound hthree
  have hweight := weight_distance_bound M δ x g rows hxM hnear hlinearBound htwo
  have hnonneg : 0 ≤ δ * n := by
    have havgNonneg : 0 ≤ average (fun s => (nearestError x s : ℝ)) := by
      calc
        0 = average (fun _ : V n => (0 : ℝ)) := (average_const 0).symm
        _ ≤ average (fun s => (nearestError x s : ℝ)) := by
          apply average_mono
          intro s
          exact Nat.cast_nonneg _
    linarith
  have hfactor : (776 : ℝ) * δ * n ≤ (2 ^ 12 : ℝ) * δ * n := by
    have hnum : (776 : ℝ) ≤ (2 ^ 12 : ℝ) := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum hnonneg
    nlinarith
  refine ⟨rows, ?_, ?_⟩
  · intro b c hbc
    exact le_trans (hmask b c hbc) hfactor
  · intro q
    exact le_trans (hweight q) hfactor

end SuperlinearMcsp.Linearity
