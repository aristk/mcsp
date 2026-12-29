/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Statements

/-!
# Lemma 5 of `dense-mcsp.tex`: from affine cells to randomized circuits

`short_mass_bit` sums the cell inequality over shallow leaves with a given answer.
`tree_mass` applies this to the two outputs in the introduction and in the note on margins.
`expected_tail` is inequality `eq:transfer`. `transfer` is Lemma 5.
-/

namespace DenseMcsp

open Finset Research.B2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Inputs with the specified answer of `t` inside the cell `E` reached after at most `k` more queries. -/
theorem short_mass_bit {ν : (ι → Bool) → ℝ} {α : ℝ} {h : ℕ}
    (law : ∀ E : System ι, E.length ≤ h → (1 - α) * U (InCell E) ≤ mass ν (InCell E))
    (answer : Bool) :
    ∀ (t : Tree ι) (E : System ι) (k : ℕ), E.length + k ≤ h →
      (1 - α) * U (fun X => InCell E X ∧ t.eval X = answer ∧ t.depth X ≤ k) ≤
        mass ν (fun X => InCell E X ∧ t.eval X = answer ∧ t.depth X ≤ k) := by
  intro t
  induction t with
  | leaf b =>
    intro E k hk
    by_cases hb : b = answer
    · have hP : ∀ X, (InCell E X ∧ (Tree.leaf b : Tree ι).eval X = answer ∧
          (Tree.leaf b : Tree ι).depth X ≤ k) ↔ InCell E X := by
        intro X; simp [Tree.eval, Tree.depth, hb]
      rw [U_congr hP, mass_congr hP]
      exact law E (by omega)
    · have hP : ∀ X, (InCell E X ∧ (Tree.leaf b : Tree ι).eval X = answer ∧
          (Tree.leaf b : Tree ι).depth X ≤ k) ↔ False := by
        intro X; simp [Tree.eval, hb]
      rw [U_congr hP, mass_congr hP, U_false, mass_false, mul_zero]
  | query a t₀ t₁ ih₀ ih₁ =>
    intro E k hk
    cases k with
    | zero =>
      have hP : ∀ X, (InCell E X ∧ (Tree.query a t₀ t₁).eval X = answer ∧
          (Tree.query a t₀ t₁).depth X ≤ 0) ↔ False := by
        intro X; simp [Tree.depth]
      rw [U_congr hP, mass_congr hP, U_false, mass_false, mul_zero]
    | succ k =>
      have hP : ∀ X, (InCell E X ∧ (Tree.query a t₀ t₁).eval X = answer ∧
          (Tree.query a t₀ t₁).depth X ≤ k + 1) ↔
          ((InCell ((a, false) :: E) X ∧ t₀.eval X = answer ∧ t₀.depth X ≤ k) ∨
            (InCell ((a, true) :: E) X ∧ t₁.eval X = answer ∧ t₁.depth X ≤ k)) := by
        intro X
        simp only [inCell_cons, Tree.eval, Tree.depth]
        cases hb : a.bit X <;> simp
      have hD : ∀ X, ¬ ((InCell ((a, false) :: E) X ∧ t₀.eval X = answer ∧ t₀.depth X ≤ k) ∧
          (InCell ((a, true) :: E) X ∧ t₁.eval X = answer ∧ t₁.depth X ≤ k)) := by
        rintro X ⟨⟨h₀, -⟩, ⟨h₁, -⟩⟩
        rw [inCell_cons] at h₀ h₁
        rw [h₀.1] at h₁
        exact Bool.false_ne_true h₁.1
      rw [U_congr hP, mass_congr hP, U_or hD, mass_or hD, mul_add]
      exact add_le_add (ih₀ _ k (by simp; omega)) (ih₁ _ k (by simp; omega))

/-- The rejecting inputs of `t` inside the cell `E` reached after at most `k` more queries. -/
theorem short_mass {ν : (ι → Bool) → ℝ} {α : ℝ} {h : ℕ}
    (law : ∀ E : System ι, E.length ≤ h → (1 - α) * U (InCell E) ≤ mass ν (InCell E)) :
    ∀ (t : Tree ι) (E : System ι) (k : ℕ), E.length + k ≤ h →
      (1 - α) * U (fun X => InCell E X ∧ t.eval X = false ∧ t.depth X ≤ k) ≤
        mass ν (fun X => InCell E X ∧ t.eval X = false ∧ t.depth X ≤ k) :=
  short_mass_bit law false

/-- A one-sided cell bound controls each answer up to the uniform mass of deep leaves. -/
theorem tree_mass {ν : (ι → Bool) → ℝ} {α : ℝ} {h : ℕ}
    (hα : α ≤ 1) (hν0 : ∀ X, 0 ≤ ν X)
    (law : ∀ E : System ι, E.length ≤ h → (1 - α) * U (InCell E) ≤ mass ν (InCell E))
    (t : Tree ι) (b : Bool) :
    (1 - α) * (U (fun X => t.eval X = b) - U (fun X => h < t.depth X)) ≤
      mass ν (fun X => t.eval X = b) := by
  have s := short_mass_bit law b t [] h (by simp)
  have e : ∀ X, (InCell ([] : System ι) X ∧ t.eval X = b ∧ t.depth X ≤ h) ↔
      (t.eval X = b ∧ ¬ h < t.depth X) := by
    intro X; simp [inCell_nil, not_lt]
  rw [U_congr e, mass_congr e] at s
  have a1 := U_le_add (fun X => t.eval X = b) (fun X => h < t.depth X)
  have a2 : mass ν (fun X => t.eval X = b ∧ ¬ h < t.depth X) ≤
      mass ν (fun X => t.eval X = b) := mass_mono hν0 fun X hX => hX.1
  have pos : 0 ≤ 1 - α := by linarith
  calc (1 - α) * (U (fun X => t.eval X = b) - U (fun X => h < t.depth X))
      ≤ (1 - α) * U (fun X => t.eval X = b ∧ ¬ h < t.depth X) :=
        mul_le_mul_of_nonneg_left (by linarith) pos
    _ ≤ _ := s
    _ ≤ _ := a2

/-- Inequality `eq:transfer`: the expected uniform mass of deep leaves. -/
theorem expected_tail {C : Type*} (coins : Finset C) (q : C → ℝ)
    (hq : ∀ i ∈ coins, 0 ≤ q i) (hsum : ∑ i ∈ coins, q i = 1)
    (f : C → (ι → Bool) → Bool) (t : C → Tree ι) (ht : ∀ i X, (t i).eval X = f i X)
    (Y : (ι → Bool) → Prop) (ν : (ι → Bool) → ℝ) {α δ : ℝ} {h : ℕ}
    (hα : α < 1) (hδ : 0 ≤ δ) (hY : U Y ≤ α ^ 2)
    (hν0 : ∀ X, 0 ≤ ν X) (hν1 : ∑ X, ν X = 1) (hνY : ∀ X, 0 < ν X → Y X)
    (law : ∀ E : System ι, E.length ≤ h → (1 - α) * U (InCell E) ≤ mass ν (InCell E))
    (yes : ∀ X, Y X → 1 / 2 + δ ≤ ∑ i ∈ coins, if f i X then q i else 0)
    (no : ∀ X, ¬ Y X → 1 / 2 + δ ≤ ∑ i ∈ coins, if f i X then 0 else q i) :
    (1 - α ^ 2) * (1 / 2 + δ) - (1 / 2 - δ) / (1 - α) ≤
      ∑ i ∈ coins, q i * U (fun X => h < (t i).depth X) := by
  -- A rejection probability of one draw, in `ind` form.
  have rej : ∀ X i, (if f i X then 0 else q i) = q i * ind (f i X = false) := by
    intro X i
    rw [ind_bool_false]
    cases f i X <;> simp
  -- Step 1: each draw loses at most its deep mass.
  have step1 : ∀ i, (1 - α) * (U (fun X => f i X = false) - U (fun X => h < (t i).depth X)) ≤
      mass ν (fun X => f i X = false) := by
    intro i
    simpa only [ht] using tree_mass hα.le hν0 law (t i) false
  -- Step 2: under `ν` the average rejection is at most `1/2 - δ`.
  have step2 : ∑ i ∈ coins, q i * mass ν (fun X => f i X = false) ≤ 1 / 2 - δ := by
    have swap : ∑ i ∈ coins, q i * mass ν (fun X => f i X = false) =
        ∑ X, ν X * ∑ i ∈ coins, q i * ind (f i X = false) := by
      simp only [mass, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun X _ => sum_congr rfl fun i _ => by ring
    rw [swap]
    have pt : ∀ X, ν X * ∑ i ∈ coins, q i * ind (f i X = false) ≤ ν X * (1 / 2 - δ) := by
      intro X
      rcases (hν0 X).lt_or_eq with hpos | hzero
      · apply mul_le_mul_of_nonneg_left _ (hν0 X)
        have hy := yes X (hνY X hpos)
        have split : ∑ i ∈ coins, q i * ind (f i X = false) =
            1 - ∑ i ∈ coins, (if f i X then q i else 0) := by
          rw [← hsum, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [← rej]
          cases f i X <;> simp
        linarith
      · rw [← hzero]; simp
    calc ∑ X, ν X * ∑ i ∈ coins, q i * ind (f i X = false)
        ≤ ∑ X, ν X * (1 / 2 - δ) := sum_le_sum fun X _ => pt X
      _ = 1 / 2 - δ := by rw [← sum_mul, hν1, one_mul]
  -- Step 3: under `U` the negative inputs alone reject with probability `(1-α²)(1/2+δ)`.
  have step3 : (1 - α ^ 2) * (1 / 2 + δ) ≤
      ∑ i ∈ coins, q i * U (fun X => f i X = false) := by
    have swap : ∑ i ∈ coins, q i * U (fun X => f i X = false) =
        (∑ X, ∑ i ∈ coins, q i * ind (f i X = false)) / Fintype.card (ι → Bool) := by
      simp only [U, mul_div_assoc', mul_sum, ← sum_div]
      rw [sum_comm]
    have pt : ∀ X, ind (¬ Y X) * (1 / 2 + δ) ≤ ∑ i ∈ coins, q i * ind (f i X = false) := by
      intro X
      by_cases hy : Y X
      · rw [ind_of_not (not_not_intro hy), zero_mul]
        exact sum_nonneg fun i hi => mul_nonneg (hq i hi) (ind_nonneg _)
      · rw [ind_of hy, one_mul]
        refine (no X hy).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
        exact rej X i
    have low : U (fun X => ¬ Y X) * (1 / 2 + δ) ≤
        ∑ i ∈ coins, q i * U (fun X => f i X = false) := by
      rw [swap]
      unfold U
      rw [div_mul_eq_mul_div, sum_mul]
      exact div_le_div_of_nonneg_right (sum_le_sum fun X _ => pt X) card_pos.le
    have hpos : 0 ≤ 1 / 2 + δ := by linarith
    calc (1 - α ^ 2) * (1 / 2 + δ) ≤ (1 - U Y) * (1 / 2 + δ) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos
      _ = U (fun X => ¬ Y X) * (1 / 2 + δ) := by rw [U_not]
      _ ≤ _ := low
  -- Step 4: combine.
  have step4 : (1 - α) * (∑ i ∈ coins, q i * U (fun X => f i X = false) -
      ∑ i ∈ coins, q i * U (fun X => h < (t i).depth X)) ≤ 1 / 2 - δ := by
    have le : ∑ i ∈ coins, q i * ((1 - α) * (U (fun X => f i X = false) -
        U (fun X => h < (t i).depth X))) ≤
        ∑ i ∈ coins, q i * mass ν (fun X => f i X = false) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (step1 i) (hq i hi)
    have e : ∑ i ∈ coins, q i * ((1 - α) * (U (fun X => f i X = false) -
        U (fun X => h < (t i).depth X))) =
        (1 - α) * (∑ i ∈ coins, q i * U (fun X => f i X = false) -
          ∑ i ∈ coins, q i * U (fun X => h < (t i).depth X)) := by
      rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hpos : 0 < 1 - α := by linarith
  have div : ∑ i ∈ coins, q i * U (fun X => f i X = false) -
      ∑ i ∈ coins, q i * U (fun X => h < (t i).depth X) ≤ (1 / 2 - δ) / (1 - α) := by
    rw [le_div_iff₀ hpos]; linarith
  linarith

/-- The final inequality of Lemma 5: `2δ - 2α² - α/(2(1-α)) > 2δ - α` and its variants. -/
theorem transfer_arith {α δ : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hδ : 0 ≤ δ) :
    2 * δ - α ≤ (1 - α ^ 2) * (1 / 2 + δ) - (1 / 2 - δ) / (1 - α) - α ^ 2 := by
  have hpos : 0 < 1 - α := by linarith
  have key : (1 / 2 - δ) / (1 - α) ≤ (1 - α ^ 2) * (1 / 2 + δ) - α ^ 2 - (2 * δ - α) := by
    rw [div_le_iff₀ hpos]
    have h1 : 0 ≤ δ * (α - α ^ 2 + α ^ 3) := by
      apply mul_nonneg hδ; nlinarith
    have h2 : 0 ≤ α * (1 / 2 - 5 / 2 * α) := by
      apply mul_nonneg hα0.le; linarith
    nlinarith
  linarith

/-- Lemma 5 of `dense-mcsp.tex`. The outer circuits read `x` in the order `order`, and
    `Pr[G > b]` is the total weight of the draws with more than `b` gates. -/
theorem transfer (tree : ExactTree) {D : ℕ} (hD : 1 ≤ D) (order : Fin D ≃ ι)
    (Y : (ι → Bool) → Prop) (ν : (ι → Bool) → ℝ) {α δ b : ℝ} {h : ℕ} (hh : 1 ≤ h)
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hY : U Y ≤ α ^ 2)
    (hν0 : ∀ X, 0 ≤ ν X) (hν1 : ∑ X, ν X = 1) (hνY : ∀ X, 0 < ν X → Y X)
    (law : ∀ E : System ι, E.length ≤ h → (1 - α) * U (InCell E) ≤ mass ν (InCell E))
    {C : Type*} (coins : Finset C) (q : C → ℝ) (hq : ∀ i ∈ coins, 0 ≤ q i)
    (hsum : ∑ i ∈ coins, q i = 1) (c : C → Circuit D)
    (yes : ∀ x, Y x →
      1 / 2 + δ ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then q i else 0)
    (no : ∀ x, ¬ Y x →
      1 / 2 + δ ≤ ∑ i ∈ coins, if (c i).eval (fun j => x (order j)) then 0 else q i)
    (hb : b < 9 * h - 6 * D)
    (hη : Real.exp (-((9 * h - 6 * D - b) ^ 2 / (18 * h))) < α ^ 2) :
    2 * δ - α < ∑ i ∈ coins, if b < (c i).cost then q i else 0 := by
  have hP0 : 0 ≤ ∑ i ∈ coins, if b < (c i).cost then q i else 0 :=
    sum_nonneg fun i hi => by split_ifs <;> [exact hq i hi; exact le_refl 0]
  rcases lt_or_ge δ 0 with hδ | hδ
  · linarith
  choose t ht using fun i => tree D hD (c i)
  let s : C → Tree ι := fun i => (t i).transport order
  have hs : ∀ i x, (s i).eval x = (c i).eval (fun j => x (order j)) := by
    intro i x
    simp only [s, Tree.eval_transport]
    exact (ht i).2.1 _
  have hτ : ∀ i, U (fun x => h < (s i).depth x) = U (fun X => h < (t i).depth X) := by
    intro i
    simp only [s, Tree.depth_transport]
    exact U_pull order (fun X => h < (t i).depth X)
  set η := Real.exp (-((9 * h - 6 * D - b) ^ 2 / (18 * h))) with hηdef
  have tau : ∀ i ∈ coins, q i * U (fun x => h < (s i).depth x) ≤
      (if b < (c i).cost then q i else 0) + q i * η := by
    intro i hi
    have hqi := hq i hi
    split_ifs with hcost
    · have := U_le_one (fun x => h < (s i).depth x)
      have : 0 ≤ q i * η := mul_nonneg hqi (Real.exp_pos _).le
      nlinarith
    · push Not at hcost
      rw [zero_add, hτ]
      apply mul_le_mul_of_nonneg_left _ hqi
      refine ((ht i).2.2 h (by omega)).trans ?_
      apply Real.exp_le_exp.2
      apply neg_le_neg
      apply div_le_div_of_nonneg_right _ (by positivity)
      have pos : 0 ≤ (9 * h - 6 * D - b : ℝ) := by linarith
      have m : (9 * h - 6 * D - b : ℝ) ≤ max (9 * (h : ℝ) - 6 * D - (c i).cost) 0 :=
        le_max_of_le_left (by linarith)
      exact pow_le_pow_left₀ pos m 2
  have tail := expected_tail coins q hq hsum (fun i x => (c i).eval (fun j => x (order j))) s
    hs Y ν (by linarith) hδ hY hν0 hν1 hνY law yes no
  have sum_tau : ∑ i ∈ coins, q i * U (fun x => h < (s i).depth x) ≤
      (∑ i ∈ coins, if b < (c i).cost then q i else 0) + η := by
    calc ∑ i ∈ coins, q i * U (fun x => h < (s i).depth x)
        ≤ ∑ i ∈ coins, ((if b < (c i).cost then q i else 0) + q i * η) := sum_le_sum tau
      _ = _ := by rw [sum_add_distrib, ← sum_mul, hsum, one_mul]
  have arith := transfer_arith hα0 hα hδ
  linarith

end DenseMcsp
