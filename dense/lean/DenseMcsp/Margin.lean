/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CommonLawProof
import DenseMcsp.ExposeFinal
import DenseMcsp.Transfer

/-!
# From a common distribution to a margin bound for real weights

For both outputs of an affine tree, sum the lower bounds on shallow leaves.
The resulting bias bound uses one law for every test. Conditioning the uniform
distribution on negative inputs costs at most the density of positive inputs.
-/

namespace DenseMcsp

open Finset Research.B2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability of either output is close to uniform if deep leaves are rare. -/
theorem tree_bias {ν : (ι → Bool) → ℝ} {α : ℝ} {h : ℕ}
    (hα0 : 0 ≤ α) (hα : α ≤ 1) (hν0 : ∀ X, 0 ≤ ν X) (hν1 : ∑ X, ν X = 1)
    (law : ∀ E : System ι, E.length ≤ h → (1 - α) * U (InCell E) ≤ mass ν (InCell E))
    (t : Tree ι) :
    |mass ν (fun X => t.eval X = true) - U (fun X => t.eval X = true)| ≤
      α + U (fun X => h < t.depth X) := by
  let P := fun X => t.eval X = true
  have hb (b : Bool) : U (fun X => t.eval X = b) - mass ν (fun X => t.eval X = b) ≤
      α + U (fun X => h < t.depth X) := by
    have hl := tree_mass hα hν0 law t b
    have hp := mul_le_mul_of_nonneg_left (U_le_one (fun X => t.eval X = b)) hα0
    have hq := mul_nonneg hα0 (U_nonneg (fun X => h < t.depth X))
    linarith
  have hf := hb false
  have he : ∀ X, t.eval X = false ↔ ¬ P X := by
    intro X
    unfold P
    cases t.eval X <;> simp
  have hc : mass ν (fun X => ¬ P X) = 1 - mass ν P := by
    simp only [mass, ind_not, sub_mul, one_mul, sum_sub_distrib, hν1]
  rw [U_congr he, mass_congr he, U_not, hc] at hf
  change |mass ν P - U P| ≤ _
  rw [abs_le]
  have ht : U P - mass ν P ≤ _ := hb true
  constructor <;> linarith

namespace Vote

/-- Uniform law conditioned on the complement of the positive set Y. -/
noncomputable def negativeLaw (Y : (ι → Bool) → Prop) (x : ι → Bool) : ℝ :=
  ind (¬ Y x) / Fintype.card (ι → Bool) / (1 - U Y)

lemma negative_prob {Y : (ι → Bool) → Prop} (hy : U Y < 1) :
    (∀ x, 0 ≤ negativeLaw Y x) ∧ (∑ x, negativeLaw Y x) = 1 := by
  have hp := sub_pos.mpr hy
  constructor
  · intro x
    exact div_nonneg (div_nonneg (ind_nonneg _) card_pos.le) hp.le
  · change (∑ x, ind (¬ Y x) / Fintype.card (ι → Bool) / (1 - U Y)) = 1
    rw [← sum_div, ← sum_div]
    change U (fun x => ¬ Y x) / (1 - U Y) = 1
    rw [U_not, div_self hp.ne']

/-- Conditioning costs at most the removed mass. -/
lemma conditioning {Y : (ι → Bool) → Prop} (hy : U Y < 1) (P : (ι → Bool) → Prop) :
    |mass (negativeLaw Y) P - U P| ≤ U Y := by
  obtain ⟨h0, h1⟩ := negative_prob hy
  have hm0 : 0 ≤ mass (negativeLaw Y) P :=
    sum_nonneg fun x _ => mul_nonneg (ind_nonneg _) (h0 x)
  have hm1 : mass (negativeLaw Y) P ≤ 1 := calc
    _ ≤ ∑ x, negativeLaw Y x := sum_le_sum fun x _ =>
      mul_le_of_le_one_left (h0 x) (ind_le_one _)
    _ = _ := h1
  have he : mass (negativeLaw Y) P * (1 - U Y) = U (fun X => P X ∧ ¬ Y X) := by
    rw [mass, sum_mul]
    conv_rhs => unfold U; rw [sum_div]
    apply sum_congr rfl
    intro x _
    have hi : ind (P x) * ind (¬ Y x) = ind (P x ∧ ¬ Y x) := by
      by_cases hp : P x
      · rw [ind_of hp, one_mul]; simp [hp]
      · rw [ind_of_not hp, zero_mul, ind_of_not (fun h => hp h.1)]
    rw [negativeLaw, mul_assoc, div_mul_cancel₀ _ (sub_pos.mpr hy).ne', ← mul_div_assoc, hi]
  have hm : U (fun x => P x ∧ ¬ Y x) ≤ U P :=
    div_le_div_of_nonneg_right (sum_le_sum fun x _ => ind_mono fun h => h.1) card_pos.le
  have h1' := mul_le_mul_of_nonneg_right hm1 (U_nonneg Y)
  have h0' := mul_nonneg hm0 (U_nonneg Y)
  rw [abs_le]
  constructor <;> linarith [U_le_add P Y]

variable {J : Type*} [Fintype J]

/-- A real linear combination of output bits. -/
noncomputable def realScore (a : J → ℝ) (f : J → (ι → Bool) → Bool) (x : ι → Bool) : ℝ :=
  ∑ j, a j * ind (f j x = true)

lemma mean (a : J → ℝ) (f : J → (ι → Bool) → Bool) (μ : (ι → Bool) → ℝ) :
    ∑ x, realScore a f x * μ x = ∑ j, a j * mass μ (fun x => f j x = true) := by
  simp only [realScore, mass, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Linear combinations cannot separate the two supports by more than their
total absolute weight times the largest difference in acceptance probabilities. -/
theorem margin_of_bias {Y : (ι → Bool) → Prop} {ν : (ι → Bool) → ℝ} {d l r : ℝ}
    (hy : U Y < 1) (hν0 : ∀ X, 0 ≤ ν X) (hν1 : ∑ X, ν X = 1) (hνY : ∀ X, 0 < ν X → Y X)
    (a : J → ℝ) (f : J → (ι → Bool) → Bool)
    (hf : ∀ j, |mass ν (fun x => f j x = true) - U (fun x => f j x = true)| ≤ d)
    (hl : ∀ x, Y x → l ≤ realScore a f x)
    (hr : ∀ x, ¬ Y x → realScore a f x ≤ r) :
    l - r ≤ (d + U Y) * ∑ j, |a j| := by
  obtain ⟨h0, h1⟩ := negative_prob hy
  have hp : l ≤ ∑ j, a j * mass ν (fun x => f j x = true) := by
    rw [← mean]
    calc
      _ = ∑ x, l * ν x := by rw [← mul_sum, hν1, mul_one]
      _ ≤ _ := by
        apply sum_le_sum
        intro x _
        rcases (hν0 x).eq_or_lt with he | he
        · rw [← he, mul_zero, mul_zero]
        exact mul_le_mul_of_nonneg_right (hl x (hνY x he)) he.le
  have hn : ∑ j, a j * mass (negativeLaw Y) (fun x => f j x = true) ≤ r := by
    rw [← mean]
    calc
      _ ≤ ∑ x, r * negativeLaw Y x := by
        apply sum_le_sum
        intro x _
        by_cases hx : Y x
        · simp only [negativeLaw, ind_of_not (not_not_intro hx), zero_div, mul_zero]
          exact le_rfl
        exact mul_le_mul_of_nonneg_right (hr x hx) (h0 x)
      _ = _ := by rw [← mul_sum, h1, mul_one]
  refine (sub_le_sub hp hn).trans ?_
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro j _
  let P := fun x => f j x = true
  have h : |mass ν P - mass (negativeLaw Y) P| ≤ d + U Y := by
    refine (abs_sub_le _ (U P) _).trans (add_le_add (hf j) ?_)
    rw [abs_sub_comm]
    exact conditioning hy P
  rw [← mul_sub]
  exact (le_abs_self _).trans (by rw [abs_mul, mul_comm]; gcongr)

/-- The margin bound of the companion note, for a distribution on a rare set
with the one-sided affine-cell guarantee of Theorem 3. -/
theorem margin {D h : ℕ} {Y : (ι → Bool) → Prop} {ν : (ι → Bool) → ℝ} {α g l r : ℝ}
    (hD : 1 ≤ D) (hh : 1 ≤ h) (order : Fin D ≃ ι)
    (hα0 : 0 ≤ α) (hα : α < 1) (hY : U Y ≤ α ^ 2)
    (hν0 : ∀ X, 0 ≤ ν X) (hν1 : ∑ X, ν X = 1) (hνY : ∀ X, 0 < ν X → Y X)
    (law : ∀ E : System ι, E.length ≤ h → (1 - α) * U (InCell E) ≤ mass ν (InCell E))
    (a : J → ℝ) (c : J → Circuit D) (hg : ∀ j, ((c j).cost : ℝ) ≤ g)
    (hl : ∀ x, Y x → l ≤ realScore a (fun j y => (c j).eval (fun k => y (order k))) x)
    (hr : ∀ x, ¬ Y x → realScore a (fun j y => (c j).eval (fun k => y (order k))) x ≤ r) :
    l - r ≤ (α + Real.exp (-((max (9 * (h : ℝ) - 6 * D - g) 0) ^ 2 / (18 * h))) + α ^ 2) *
      ∑ j, |a j| := by
  have hy : U Y < 1 := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_le_add_right hY _) (by positivity))
  refine margin_of_bias hy hν0 hν1 hνY a _ ?_ hl hr
  intro j
  obtain ⟨t, _, ht, htail⟩ := exactTree D hD (c j)
  have hb := tree_bias hα0 hα.le hν0 hν1 law (t.transport order)
  simp only [Tree.eval_transport, Tree.depth_transport, ht] at hb
  refine hb.trans (add_le_add_right ?_ _)
  rw [U_pull order (fun X => h < t.depth X)]
  refine (htail h hh).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (by linarith [hg j]) le_rfl) _

/-- Specialization to the common distribution at any admissible MCSP threshold. -/
theorem margin_mcsp {n u h : ℕ} {σ g l r : ℝ} (hn : 2 ^ 128 ≤ n) (hu : 40 ≤ u)
    (huw : u ≤ wOf n) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hρ : 0 < rho n u σ)
    (hh : 1 ≤ h) (hhρ : (h : ℝ) ≤ rho n u σ * 2 ^ n) (order : Fin (2 ^ n) ≃ Bits n)
    (a : J → ℝ) (c : J → Circuit (2 ^ n)) (hg : ∀ j, ((c j).cost : ℝ) ≤ g)
    (hl : ∀ x : Table n, MCSP x (sOf n σ) →
      l ≤ realScore a (fun j y => (c j).eval (fun k => y (order k))) x)
    (hr : ∀ x : Table n, ¬ MCSP x (sOf n σ) →
      realScore a (fun j y => (c j).eval (fun k => y (order k))) x ≤ r) :
    l - r ≤ (alpha n u +
      Real.exp (-((max (9 * (h : ℝ) - 6 * 2 ^ n - g) 0) ^ 2 / (18 * h))) + alpha n u ^ 2) *
        ∑ j, |a j| := by
  obtain ⟨hy, ν, h0, h1, hνy, law⟩ := commonLaw n u σ hn hu huw hσ0 hσ1 hρ
  have ha0 : 0 ≤ alpha n u := by unfold alpha; positivity
  have ha : alpha n u < 1 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  have hlaw : ∀ E : System (Bits n), E.length ≤ h →
      (1 - alpha n u) * U (InCell E) ≤ mass ν (InCell E) :=
    fun E he => law E ((show (E.length : ℝ) ≤ h by exact_mod_cast he).trans hhρ)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    margin Nat.one_le_two_pow hh order ha0 ha hy h0 h1 hνy hlaw a c hg hl hr

end Vote
end DenseMcsp
