/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ShiftCount
import DenseMcsp.Fibers

set_option linter.unusedSectionVars false

/-!
# Coverage of a full-rank cell (§5.3)

For a surjective `F : 𝔽₂^{cols × G} → Q`, the number of triples (shifts, seeds, data) with
`F X = b` is at least `(1 - Bδ - Bε) / |Q|` of all triples, where `δ` bounds the probability
that a row carries too many marks and `ε` is the condenser failure.
-/

namespace DenseMcsp

open Finset Module

variable {cols G T Q : Type} [Fintype cols] [DecidableEq cols] [AddCommGroup G] [Fintype G]
  [DecidableEq G] [AddCommGroup T] [Module (ZMod 2) T] [Fintype T] [AddCommGroup Q]
  [Module (ZMod 2) Q] [Fintype Q] [DecidableEq Q] {B : ℕ} {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ]
  [Inhabited Ξ] [FiniteDimensional (ZMod 2) Q]

/-- For good shifts and seeds the fiber of the data map has exactly `|T|^B / |Q|` elements. -/
theorem fiber_dataMap (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (e : G ≃ Fin B)
    (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (h : cols → G) (ξ : Fin B → Ξ)
    (hs : Function.Surjective (dataMap F e Am h ξ)) (b : Q) :
    (univ.filter fun Y : Fin B → T => dataMap F e Am h ξ Y = b).card * Fintype.card Q =
      Fintype.card T ^ B := by
  have := fiber_card_of_surj (dataMap F e Am h ξ).toAddMonoidHom hs b
  rw [Fintype.card_fun, Fintype.card_fin] at this
  convert this using 3
  rfl

open Classical in
/-- The count of triples `(h, ξ, Y)` with `F X = b`. -/
theorem coverage_count (F : (cols × G → ZMod 2) →ₗ[ZMod 2] Q) (e : G ≃ Fin B)
    (Am : Ξ → T →ₗ[ZMod 2] (cols → ZMod 2)) (b : Q) (Hg : Finset (cols → G)) (δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hbad : (Fintype.card (cols → G) : ℝ) - Hg.card ≤ B * δ * Fintype.card (cols → G))
    (hseeds : ∀ h ∈ Hg,
      ((univ.filter fun ξ : Fin B → Ξ => ¬ Function.Surjective (dataMap F e Am h ξ)).card : ℝ) ≤
        B * ε * (Fintype.card Ξ : ℝ) ^ B) :
    (1 - B * δ - B * ε) * Fintype.card (cols → G) * (Fintype.card Ξ : ℝ) ^ B *
        (Fintype.card T : ℝ) ^ B ≤
      ((univ.filter fun ω : (cols → G) × (Fin B → Ξ) × (Fin B → T) =>
          F (tableX e Am ω.1 ω.2.1 ω.2.2) = b).card : ℝ) * Fintype.card Q := by
  set c : (cols → G) → (Fin B → Ξ) → ℕ := fun h ξ =>
    (univ.filter fun Y : Fin B → T => dataMap F e Am h ξ Y = b).card with hc
  have hN : (univ.filter fun ω : (cols → G) × (Fin B → Ξ) × (Fin B → T) =>
      F (tableX e Am ω.1 ω.2.1 ω.2.2) = b).card = ∑ h, ∑ ξ, c h ξ := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hc]
    simp only [dataMap_apply]
    rw [Finset.card_filter]
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  -- pointwise lower bound
  have hpt : ∀ h ξ, (if h ∈ Hg ∧ Function.Surjective (dataMap F e Am h ξ)
      then (Fintype.card T : ℝ) ^ B else 0) ≤ (c h ξ : ℝ) * Fintype.card Q := by
    intro h ξ
    split_ifs with hh
    · have := fiber_dataMap F e Am h ξ hh.2 b
      have h2 : (c h ξ : ℝ) * Fintype.card Q = (Fintype.card T : ℝ) ^ B := by
        rw [hc]; exact_mod_cast this
      exact h2.ge
    · positivity
  have hsum : ∑ h, ∑ ξ, (if h ∈ Hg ∧ Function.Surjective (dataMap F e Am h ξ)
      then (Fintype.card T : ℝ) ^ B else 0) ≤ ((∑ h, ∑ ξ, c h ξ : ℕ) : ℝ) * Fintype.card Q := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun ξ _ => hpt h ξ
  rw [hN]
  refine le_trans ?_ hsum
  -- count the good pairs
  have hgood : ∀ h ∈ Hg, (1 - B * ε) * (Fintype.card Ξ : ℝ) ^ B ≤
      ((univ.filter fun ξ : Fin B → Ξ => Function.Surjective (dataMap F e Am h ξ)).card : ℝ) := by
    intro h hh
    have h1 := hseeds h hh
    have h2 : ((univ.filter fun ξ : Fin B → Ξ => Function.Surjective (dataMap F e Am h ξ)).card : ℝ)
        + ((univ.filter fun ξ : Fin B → Ξ => ¬ Function.Surjective (dataMap F e Am h ξ)).card : ℝ)
        = (Fintype.card Ξ : ℝ) ^ B := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin B → Ξ)))
        (fun ξ => Function.Surjective (dataMap F e Am h ξ))
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at this
      exact_mod_cast this
    nlinarith
  have hrow : ∀ h, (∑ ξ, (if h ∈ Hg ∧ Function.Surjective (dataMap F e Am h ξ)
      then (Fintype.card T : ℝ) ^ B else 0)) =
      if h ∈ Hg then (Fintype.card T : ℝ) ^ B *
        ((univ.filter fun ξ : Fin B → Ξ => Function.Surjective (dataMap F e Am h ξ)).card : ℝ)
      else 0 := by
    intro h
    by_cases hh : h ∈ Hg
    · simp only [hh, true_and, ite_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp [hh]
  have htot : ∑ h, (if h ∈ Hg then (Fintype.card T : ℝ) ^ B *
        ((univ.filter fun ξ : Fin B → Ξ => Function.Surjective (dataMap F e Am h ξ)).card : ℝ)
      else 0) ≥ (Hg.card : ℝ) * ((Fintype.card T : ℝ) ^ B * ((1 - B * ε) * (Fintype.card Ξ : ℝ) ^ B)) := by
    rw [← Finset.sum_filter]
    have : (univ.filter fun h : cols → G => h ∈ Hg) = Hg := by ext h; simp
    rw [this]
    calc (Hg.card : ℝ) * ((Fintype.card T : ℝ) ^ B * ((1 - B * ε) * (Fintype.card Ξ : ℝ) ^ B))
        = ∑ _h ∈ Hg, (Fintype.card T : ℝ) ^ B * ((1 - B * ε) * (Fintype.card Ξ : ℝ) ^ B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ Hg, (Fintype.card T : ℝ) ^ B *
          ((univ.filter fun ξ : Fin B → Ξ => Function.Surjective (dataMap F e Am h ξ)).card : ℝ) :=
          Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_left (hgood h hh) (by positivity)
  simp only [hrow]
  by_cases hβ : (B : ℝ) * ε ≤ 1
  · refine le_trans ?_ htot
    have hK : (0 : ℝ) ≤ (Fintype.card Ξ : ℝ) ^ B * (Fintype.card T : ℝ) ^ B := by positivity
    have hHg : (1 - B * δ) * Fintype.card (cols → G) ≤ (Hg.card : ℝ) := by linarith
    have hβ0 : (0 : ℝ) ≤ B * ε := by positivity
    have ha0 : (0 : ℝ) ≤ B * δ := by positivity
    have hH0 : (0 : ℝ) ≤ Fintype.card (cols → G) := by positivity
    have h1 : (1 - B * δ - B * ε) * Fintype.card (cols → G) ≤ (Hg.card : ℝ) * (1 - B * ε) := by
      nlinarith [mul_nonneg hβ0 ha0, mul_nonneg (mul_nonneg hβ0 ha0) hH0]
    calc (1 - B * δ - B * ε) * Fintype.card (cols → G) * (Fintype.card Ξ : ℝ) ^ B *
          (Fintype.card T : ℝ) ^ B
        = ((1 - B * δ - B * ε) * Fintype.card (cols → G)) *
          ((Fintype.card Ξ : ℝ) ^ B * (Fintype.card T : ℝ) ^ B) := by ring
      _ ≤ ((Hg.card : ℝ) * (1 - B * ε)) *
          ((Fintype.card Ξ : ℝ) ^ B * (Fintype.card T : ℝ) ^ B) :=
        mul_le_mul_of_nonneg_right h1 hK
      _ = (Hg.card : ℝ) * ((Fintype.card T : ℝ) ^ B * ((1 - B * ε) * (Fintype.card Ξ : ℝ) ^ B)) := by ring
  · push Not at hβ
    have hneg : (1 - B * δ - B * ε) * Fintype.card (cols → G) * (Fintype.card Ξ : ℝ) ^ B *
        (Fintype.card T : ℝ) ^ B ≤ 0 := by
      have : 1 - B * δ - B * ε ≤ 0 := by nlinarith [mul_nonneg (Nat.cast_nonneg B) hδ]
      have h2 : (0 : ℝ) ≤ (Fintype.card (cols → G) : ℝ) * (Fintype.card Ξ : ℝ) ^ B *
          (Fintype.card T : ℝ) ^ B := by positivity
      nlinarith
    refine le_trans hneg (Finset.sum_nonneg fun h _ => ?_)
    split_ifs <;> positivity

end DenseMcsp
