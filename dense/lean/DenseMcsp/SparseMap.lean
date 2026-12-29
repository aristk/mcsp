/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.BinomBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting

set_option linter.unusedSectionVars false

/-!
# The sparse map `S` of the intersecting code (§4.1)

`S : 𝔽₂^{n} → 𝔽₂^{h}` has `8` random ones in every column (rows sampled with replacement).
A set `J` of `j` columns has a vanishing sum only if every sampled row is hit an even number of
times, hence the rows used lie in a set of at most `4j` rows.
-/

namespace DenseMcsp

open Finset

variable {n h : ℕ}

/-- The multiplicity of the row `r` in column `i`. -/
def mult (ρ : Fin n → Fin 8 → Fin h) (i : Fin n) (r : Fin h) : ZMod 2 :=
  ((univ.filter fun t : Fin 8 => ρ i t = r).card : ZMod 2)

/-- The sparse map. -/
def sparseMap (ρ : Fin n → Fin 8 → Fin h) (x : Fin n → ZMod 2) : Fin h → ZMod 2 :=
  fun r => ∑ i, x i * mult ρ i r

/-- If the sum over the support `J` vanishes, every row is hit an even number of times by the
samples of `J`. -/
theorem even_of_sparse_zero (ρ : Fin n → Fin 8 → Fin h) (J : Finset (Fin n))
    (x : Fin n → ZMod 2) (hx : ∀ i, x i ≠ 0 ↔ i ∈ J) (h0 : sparseMap ρ x = 0) (r : Fin h) :
    Even ((J ×ˢ (univ : Finset (Fin 8))).filter fun p => ρ p.1 p.2 = r).card := by
  classical
  have hxi : ∀ i, x i = if i ∈ J then 1 else 0 := by
    intro i
    by_cases hi : i ∈ J
    · have : x i ≠ 0 := (hx i).2 hi
      have hc : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
      rcases hc (x i) with h | h
      · exact absurd h this
      · simp [h, hi]
    · have : ¬ x i ≠ 0 := fun h => hi ((hx i).1 h)
      simpa [hi] using this
  have h1 := congrFun h0 r
  simp only [sparseMap, hxi, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter] at h1
  have h2 : ((J ×ˢ (univ : Finset (Fin 8))).filter fun p => ρ p.1 p.2 = r).card =
      ∑ i ∈ J, (univ.filter fun t : Fin 8 => ρ i t = r).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  rw [h2]
  have : ((∑ i ∈ J, (univ.filter fun t : Fin 8 => ρ i t = r).card : ℕ) : ZMod 2) = 0 := by
    push_cast
    simpa [mult] using h1
  exact (ZMod.natCast_eq_zero_iff_even).mp this

theorem image_card_le (ρ : Fin n → Fin 8 → Fin h) (J : Finset (Fin n))
    (heven : ∀ r, Even ((J ×ˢ (univ : Finset (Fin 8))).filter fun p => ρ p.1 p.2 = r).card) :
    ((J ×ˢ (univ : Finset (Fin 8))).image fun p => ρ p.1 p.2).card * 2 ≤ 8 * J.card := by
  classical
  set A := J ×ˢ (univ : Finset (Fin 8)) with hA
  set P := A.image fun p => ρ p.1 p.2 with hP
  have hcard : A.card = 8 * J.card := by
    rw [hA, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hsum : A.card = ∑ r ∈ P, (A.filter fun p => ρ p.1 p.2 = r).card :=
    Finset.card_eq_sum_card_image (fun p : Fin n × Fin 8 => ρ p.1 p.2) A
  have h2 : ∀ r ∈ P, 2 ≤ (A.filter fun p => ρ p.1 p.2 = r).card := by
    intro r hr
    obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hr
    have hpos : 0 < (A.filter fun p => ρ p.1 p.2 = r).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpr⟩⟩
    obtain ⟨m, hm⟩ := heven r
    omega
  have : P.card * 2 ≤ ∑ r ∈ P, (A.filter fun p => ρ p.1 p.2 = r).card := by
    calc P.card * 2 = ∑ _r ∈ P, 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum h2
  omega

theorem count_in (J : Finset (Fin n)) (R' : Finset (Fin h)) :
    (univ.filter fun ρ : Fin n → Fin 8 → Fin h => ∀ i ∈ J, ∀ t, ρ i t ∈ R').card =
      R'.card ^ (8 * J.card) * h ^ (8 * (n - J.card)) := by
  classical
  have h1 : (univ.filter fun ρ : Fin n → Fin 8 → Fin h => ∀ i ∈ J, ∀ t, ρ i t ∈ R') =
      Fintype.piFinset fun i => Fintype.piFinset fun _t : Fin 8 => if i ∈ J then R' else univ := by
    ext ρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hρ i t
      by_cases hi : i ∈ J
      · simp [hi, hρ i hi t]
      · simp [hi]
    · intro hρ i hi t
      have := hρ i t
      simpa [hi] using this
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ i : Fin n, (Fintype.piFinset fun _t : Fin 8 => if i ∈ J then R' else univ).card =
      if i ∈ J then R'.card ^ 8 else h ^ 8 := by
    intro i
    rw [Fintype.card_piFinset]
    by_cases hi : i ∈ J <;> simp [hi]
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h3 : (univ.filter fun i : Fin n => i ∈ J) = J := by ext i; simp
  have h4 : (univ.filter fun i : Fin n => ¬ i ∈ J).card = n - J.card := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => i ∈ J)
    rw [Finset.card_univ, Fintype.card_fin, h3] at this
    omega
  rw [h3, h4, ← pow_mul, ← pow_mul]

/-- Samples whose column sums vanish on `J`. -/
def BadOn (ρ : Fin n → Fin 8 → Fin h) (J : Finset (Fin n)) : Prop :=
  ∀ r, Even ((J ×ˢ (univ : Finset (Fin 8))).filter fun p => ρ p.1 p.2 = r).card

instance (ρ : Fin n → Fin 8 → Fin h) (J : Finset (Fin n)) : Decidable (BadOn ρ J) := by
  unfold BadOn; infer_instance

theorem bad_card_le (J : Finset (Fin n)) (hj : 4 * J.card ≤ h) :
    ((univ.filter fun ρ : Fin n → Fin 8 → Fin h => BadOn ρ J).card : ℝ) ≤
      (h.choose (4 * J.card) : ℝ) * ((4 * J.card : ℝ) ^ (8 * J.card) *
        (h : ℝ) ^ (8 * (n - J.card))) := by
  classical
  have hsub : (univ.filter fun ρ : Fin n → Fin 8 → Fin h => BadOn ρ J) ⊆
      (Finset.powersetCard (4 * J.card) (univ : Finset (Fin h))).biUnion fun R' =>
        univ.filter fun ρ : Fin n → Fin 8 → Fin h => ∀ i ∈ J, ∀ t, ρ i t ∈ R' := by
    intro ρ hρ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    have hP := image_card_le ρ J hρ
    obtain ⟨u, hsu, -, hu⟩ := Finset.exists_subsuperset_card_eq (s := (J ×ˢ (univ : Finset (Fin 8))).image
      fun p => ρ p.1 p.2) (t := (univ : Finset (Fin h))) (n := 4 * J.card) (Finset.subset_univ _)
      (by omega) (by simpa using hj)
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨u, ⟨Finset.subset_univ _, hu⟩, fun i hi t => hsu ?_⟩
    exact Finset.mem_image.mpr ⟨(i, t), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
  calc ((univ.filter fun ρ : Fin n → Fin 8 → Fin h => BadOn ρ J).card : ℝ)
      ≤ (((Finset.powersetCard (4 * J.card) (univ : Finset (Fin h))).biUnion fun R' =>
        univ.filter fun ρ : Fin n → Fin 8 → Fin h => ∀ i ∈ J, ∀ t, ρ i t ∈ R').card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ R' ∈ Finset.powersetCard (4 * J.card) (univ : Finset (Fin h)),
        ((univ.filter fun ρ : Fin n → Fin 8 → Fin h => ∀ i ∈ J, ∀ t, ρ i t ∈ R').card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ _R' ∈ Finset.powersetCard (4 * J.card) (univ : Finset (Fin h)),
        ((4 * J.card : ℝ) ^ (8 * J.card) * (h : ℝ) ^ (8 * (n - J.card))) := by
        refine Finset.sum_congr rfl fun R' hR' => ?_
        rw [count_in, (Finset.mem_powersetCard.mp hR').2]
        push_cast; ring
    _ = _ := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

theorem geom16 (m : ℕ) : ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ (j + 1) ≤ 1 / 15 := by
  have h1 : ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ (j + 1) =
      (1 / 16) * ∑ j ∈ Finset.range m, (1 / 16 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 16) ^ m := by positivity
  have h2 : (0 : ℝ) < (1 / 16) ^ m := by positivity
  have h3 : (((1 / 16 : ℝ) ^ m - 1) / ((1 / 16 : ℝ) - 1)) = (1 - (1 / 16 : ℝ) ^ m) * (16 / 15) := by
    rw [div_eq_iff (by norm_num)]
    ring
  rw [h3]
  nlinarith

theorem term_le (h j : ℕ) (hj : 1 ≤ j) (hjh : 128 * j ≤ h) :
    ((2 * h).choose j : ℝ) * ((h.choose (4 * j) : ℝ) * ((4 * j : ℝ) ^ (8 * j) *
        (h : ℝ) ^ (8 * (2 * h - j)))) ≤ (1 / 16 : ℝ) ^ j * (h : ℝ) ^ (16 * h) := by
  have h0 : 0 < h := by omega
  have hh0 : (0 : ℝ) < h := by exact_mod_cast h0
  have := sparse_term h j hj hjh
  have hexp : (h : ℝ) ^ (16 * h) = (h : ℝ) ^ (8 * j) * (h : ℝ) ^ (8 * (2 * h - j)) := by
    rw [← pow_add]; congr 1; omega
  have hq : (4 * j / (h : ℝ)) ^ (8 * j) * (h : ℝ) ^ (8 * j) = (4 * j : ℝ) ^ (8 * j) := by
    rw [← mul_pow]; field_simp
  calc _ = (((2 * h).choose j : ℝ) * (h.choose (4 * j) : ℝ) * (4 * j / (h : ℝ)) ^ (8 * j)) *
        ((h : ℝ) ^ (8 * j) * (h : ℝ) ^ (8 * (2 * h - j))) := by
        rw [← hq]; ring
    _ ≤ (1 / 16 : ℝ) ^ j * (h : ℝ) ^ (16 * h) := by
        rw [← hexp]
        exact mul_le_mul_of_nonneg_right this (by positivity)

theorem exists_sparse (h : ℕ) :
    ∃ ρ : Fin (2 * h) → Fin 8 → Fin h, ∀ x : Fin (2 * h) → ZMod 2, x ≠ 0 →
      128 * (univ.filter fun i => x i ≠ 0).card ≤ h → sparseMap ρ x ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set m := h / 128 with hm
  have hcover : (univ : Finset (Fin (2 * h) → Fin 8 → Fin h)) ⊆
      (Finset.Ico 1 (m + 1)).biUnion fun j => (Finset.powersetCard j (univ : Finset (Fin (2 * h)))).biUnion
        fun J => univ.filter fun ρ => BadOn ρ J := by
    intro ρ _
    obtain ⟨x, hx0, hxw, hxz⟩ := hcon ρ
    set J := univ.filter fun i => x i ≠ 0 with hJ
    have hJpos : 1 ≤ J.card := by
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, hJ, Finset.filter_eq_empty_iff]
      intro hall
      apply hx0
      funext i
      by_contra hi
      exact hall (Finset.mem_univ i) hi
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_powersetCard, Finset.mem_filter,
      Finset.mem_univ, true_and]
    refine ⟨J.card, ⟨hJpos, by omega⟩, J, ⟨Finset.subset_univ _, rfl⟩, ?_⟩
    exact fun r => even_of_sparse_zero ρ J x (fun i => by simp [hJ]) hxz r
  have hcard : ((univ : Finset (Fin (2 * h) → Fin 8 → Fin h)).card : ℝ) = (h : ℝ) ^ (16 * h) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    push_cast
    rw [← pow_mul]; congr 1; ring
  have hle : ((univ : Finset (Fin (2 * h) → Fin 8 → Fin h)).card : ℝ) ≤
      ∑ j ∈ Finset.Ico 1 (m + 1), (1 / 16 : ℝ) ^ j * (h : ℝ) ^ (16 * h) := by
    calc _ ≤ (((Finset.Ico 1 (m + 1)).biUnion fun j => (Finset.powersetCard j
          (univ : Finset (Fin (2 * h)))).biUnion
          fun J => univ.filter fun ρ => BadOn ρ J).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcover
      _ ≤ ∑ j ∈ Finset.Ico 1 (m + 1), (((Finset.powersetCard j
          (univ : Finset (Fin (2 * h)))).biUnion
          fun J => univ.filter fun ρ => BadOn ρ J).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Ico 1 (m + 1), ∑ J ∈ Finset.powersetCard j (univ : Finset (Fin (2 * h))),
          ((univ.filter fun ρ : Fin (2 * h) → Fin 8 → Fin h => BadOn ρ J).card : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.Ico 1 (m + 1), (1 / 16 : ℝ) ^ j * (h : ℝ) ^ (16 * h) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hjm : 128 * j ≤ h := by
            have : j ≤ h / 128 := by omega
            have := Nat.mul_div_le h 128
            omega
          calc ∑ J ∈ Finset.powersetCard j (univ : Finset (Fin (2 * h))),
                ((univ.filter fun ρ : Fin (2 * h) → Fin 8 → Fin h => BadOn ρ J).card : ℝ)
              ≤ ∑ _J ∈ Finset.powersetCard j (univ : Finset (Fin (2 * h))),
                ((h.choose (4 * j) : ℝ) * ((4 * j : ℝ) ^ (8 * j) * (h : ℝ) ^ (8 * (2 * h - j)))) := by
                refine Finset.sum_le_sum fun J hJ => ?_
                have hc := (Finset.mem_powersetCard.mp hJ).2
                have := bad_card_le (n := 2 * h) (h := h) J (by rw [hc]; omega)
                rw [hc] at this
                exact this
            _ = _ := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
            _ ≤ _ := term_le h j hj.1 hjm
  rw [hcard, ← Finset.sum_mul] at hle
  have hsum : ∑ j ∈ Finset.Ico 1 (m + 1), (1 / 16 : ℝ) ^ j ≤ 1 / 15 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    have := geom16 m
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
    ring
  have hpos : (0 : ℝ) < (h : ℝ) ^ (16 * h) := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; simp
    · have : (0 : ℝ) < h := by exact_mod_cast h0
      positivity
  nlinarith [mul_le_mul_of_nonneg_right hsum hpos.le]

end DenseMcsp
