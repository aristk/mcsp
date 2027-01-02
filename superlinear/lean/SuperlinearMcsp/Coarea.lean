/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite cut integration for the balancing graph

Each element of the edge type is counted once even for parallel edges or
loops. Removing the smallest positive level from a function removes exactly
one multiple of the corresponding cut from the sum of absolute differences.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

structure Graph (V E : Type*) where
  src : E → V
  dst : E → V

variable {V E : Type*}

def grad (g : Graph V E) (x : V → ℝ) (e : E) := x (g.src e) - x (g.dst e)

def flag (s : Finset V) (v : V) : ℝ := if v ∈ s then 1 else 0

variable [Fintype V]

def support (x : V → ℝ) : Finset V := univ.filter fun i ↦ 0 < x i

theorem mem_support (x : V → ℝ) (i : V) : i ∈ support x ↔ 0 < x i := by
  simp [support]

theorem sum_flag (s : Finset V) : (∑ i, flag s i) = (s.card : ℝ) := by
  simp [flag, sum_ite_mem]

/-- At most half the entries are strictly on either side of the median.
Repeated values do not require a separate order convention. -/
theorem median [Nonempty V] (z : V → ℝ) :
    ∃ c : ℝ, 2 * (univ.filter fun i ↦ c < z i).card ≤ Fintype.card V ∧
      2 * (univ.filter fun i ↦ z i < c).card ≤ Fintype.card V := by
  let upper := fun i ↦ univ.filter fun j ↦ z i < z j
  let s := univ.filter fun i ↦ 2 * (upper i).card ≤ Fintype.card V
  have hs : s.Nonempty := by
    obtain ⟨i, hi, hmax⟩ := exists_max_image univ z univ_nonempty
    have hu : upper i = ∅ := by
      ext j
      simp [upper, not_lt.mpr (hmax j (mem_univ j))]
    exact ⟨i, mem_filter.mpr ⟨hi, by simp [hu]⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image s z hs
  refine ⟨z i, (mem_filter.mp hi).2, ?_⟩
  let low := univ.filter fun j ↦ z j < z i
  change 2 * low.card ≤ Fintype.card V
  by_cases hn : low.Nonempty
  · obtain ⟨j, hj, hmax⟩ := exists_max_image low z hn
    have hji := (mem_filter.mp hj).2
    have hj' : ¬2 * (upper j).card ≤ Fintype.card V :=
      fun h ↦ not_le_of_gt hji (hmin j (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hlow : low ⊆ univ.filter (fun v ↦ ¬ z j < z v) :=
      fun v hv ↦ mem_filter.mpr ⟨mem_univ _, not_lt.mpr (hmax v hv)⟩
    have hcard := card_le_card hlow
    have htot := card_filter_add_card_filter_not (s := univ) (fun v ↦ z j < z v)
    rw [card_univ] at htot
    unfold upper at hj'
    omega
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp

private theorem layer_edge (x : V → ℝ) {a : ℝ} (ha : 0 < a) (hx : ∀ i, 0 ≤ x i)
    (hmin : ∀ i, 0 < x i → a ≤ x i) (i j : V) :
    |x i - x j| = |max (x i - a) 0 - max (x j - a) 0| +
      a * |flag (support x) i - flag (support x) j| := by
  by_cases hi : 0 < x i
  · have hi' := hmin i hi
    rw [max_eq_left (sub_nonneg.mpr hi'), flag, ite_eq_left ((mem_support _ _).mpr hi)]
    by_cases hj : 0 < x j
    · rw [max_eq_left (sub_nonneg.mpr (hmin j hj)), flag, ite_eq_left ((mem_support _ _).mpr hj)]
      simp
    · have hzero := le_antisymm (not_lt.mp hj) (hx j)
      rw [flag, ite_eq_right (mt (mem_support _ _).mp hj), hzero]
      simp [max_eq_right (neg_nonpos.mpr ha.le), abs_of_pos hi, abs_of_nonneg (sub_nonneg.mpr hi')]
  · have hzero := le_antisymm (not_lt.mp hi) (hx i)
    rw [flag, ite_eq_right (mt (mem_support _ _).mp hi), hzero, flag]
    by_cases hj : 0 < x j
    · have hj' := hmin j hj
      rw [ite_eq_left ((mem_support _ _).mpr hj)]
      simp [max_eq_left (sub_nonneg.mpr hj'), max_eq_right (neg_nonpos.mpr ha.le),
        abs_of_pos hj, abs_of_nonpos (sub_nonpos.mpr hj')]
    · rw [ite_eq_right (mt (mem_support _ _).mp hj), le_antisymm (not_lt.mp hj) (hx j)]
      simp

variable [Fintype E]

/-- The cut and degree hypotheses in §12.2, specialized to constants 10 and 96. -/
structure Expands (g : Graph V E) : Prop where
  cuts : ∀ s : Finset V, 2 * s.card ≤ Fintype.card V →
    (s.card : ℝ) ≤ 10 * ∑ e, |grad g (flag s) e|
  degree : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) →
    (∑ e, (x (g.src e) + x (g.dst e))) ≤ 96 * ∑ i, x i

variable {g : Graph V E}

theorem coarea (hg : Expands g) (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hs : 2 * (support x).card ≤ Fintype.card V) :
    (∑ i, x i) ≤ 10 * ∑ e, |grad g x e| := by
  induction h : (support x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hn : (support x).Nonempty
    · obtain ⟨v, hv, hmin⟩ := exists_min_image (support x) x hn
      let a := x v
      let y := fun i ↦ max (x i - a) 0
      have ha : 0 < a := (mem_support _ _).mp hv
      have hy (i : V) : 0 ≤ y i := le_max_right _ _
      have ht : support y ⊂ support x := by
        constructor
        · intro i hi
          have hp := (mem_support _ _).mp hi
          have : a < x i := by simpa [y, lt_max_iff] using hp
          exact (mem_support _ _).mpr (ha.trans this)
        · intro h'
          have hp := (mem_support _ _).mp (h' hv)
          simp [y, a] at hp
      have htl := card_lt_card ht
      have hrec := ih _ (by omega : (support y).card < n) y hy (by omega) rfl
      have hdecomp : (∑ i, x i) = (∑ i, y i) + a * ((support x).card : ℝ) := by
        rw [← sum_flag, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ support x
        · have hi' : a ≤ x i := hmin i hi
          simp [y, max_eq_left (sub_nonneg.mpr hi'), flag, hi]
        · have hzero := le_antisymm (not_lt.mp (mt (mem_support _ _).mpr hi)) (hx i)
          simp [y, hzero, flag, hi, max_eq_right (neg_nonpos.mpr ha.le)]
      have hedges : (∑ e, |grad g x e|) = (∑ e, |grad g y e|) +
          a * (∑ e, |grad g (flag (support x)) e|) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl (fun e _ ↦ layer_edge x ha hx
          (fun i hi ↦ hmin i ((mem_support _ _).mpr hi)) (g.src e) (g.dst e))
      rw [hdecomp, hedges]
      linarith only [hrec, mul_le_mul_of_nonneg_left (hg.cuts (support x) hs) ha.le]
    · have hz : x = fun _ ↦ 0 := by
        funext i
        exact le_antisymm (not_lt.mp fun hi ↦ hn ⟨i, (mem_support _ _).mpr hi⟩) (hx i)
      simp [hz, grad]

end SuperlinearMcsp.Flow
