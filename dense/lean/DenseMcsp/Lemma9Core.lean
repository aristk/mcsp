/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.StageFamily
import DenseMcsp.FinalFamily

set_option linter.unusedSectionVars false

/-!
# Lemma 9, structural core (§4)

`T` stages of block groups with a reused matrix, followed by a final sample of one position per
block of an intersecting-code word, give a map that is injective on `V0` except with probability
`T δ + ε_f`.
-/

namespace DenseMcsp

open Finset Module

variable {ι κ G : Type} {P : ℕ} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {b B : ℕ}
  (G) [Fintype G] [Nonempty G] [MeasurableSpace G] [DiscreteMeasurableSpace G]
  [AddCommGroup G] [DecidableEq G] [Inhabited G] {off : κ → G → Fin P → ι}

/-- The final observation of a choice `φ` of one position in each of `j` blocks. -/
def ofinal {j : ℕ} {G' : Type} (E : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j × G' → ZMod 2))
    (φ : Fin j → G') : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j → ZMod 2) :=
  LinearMap.pi fun i => (LinearMap.proj (i, φ i) : (Fin j × G' → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp E

theorem finrank_obs (B b : ℕ) :
    finrank (ZMod 2) (Fin B → Fin b → ZMod 2) = B * b := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

open Classical in
theorem lemma9_core (hs : BlockSpec G off) (hP : 0 < (P : ℝ))
    (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    (hint : ∀ v : Fin b → ZMod 2, v ≠ 0 → ∀ x : κ × Fin P → ZMod 2, x ≠ 0 →
      ∃ i, (D.mulVec v) i ≠ 0 ∧ (E.mulVec x) i ≠ 0)
    (N0 κ' : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h2b : (2 * b : ℝ) ≤ (N0 : ℝ) / Fintype.card G - ε)
    (hκ : N0 + B * Fintype.card (κ × Fin P) ≤ κ')
    {j : ℕ} {G' : Type} [Fintype G'] [Nonempty G'] [DecidableEq G']
    (Ec : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j × G' → ZMod 2)) (w0 : ℕ)
    (hEc : ∀ x, x ≠ 0 → w0 ≤ (univ.filter fun p : Fin j × G' => Ec x p ≠ 0).card)
    (T : ℕ) (V0 : Submodule (ZMod 2) (ι → ZMod 2)) (R : ℕ) (hR : finrank (ZMod 2) V0 ≤ R)
    (hTm : R ≤ κ' + T * (B * b)) :
    ((univ.filter fun p : (Fin T → ((Fin B → (κ → G)) × (ι' → ZMod 2))) × (Fin j → G') =>
        ∃ x ∈ V0, x ≠ 0 ∧ (∀ t, ostage off D E (p.1 t) x = 0) ∧ ofinal Ec p.2 x = 0).card : ℝ) ≤
      (T * (B * Real.exp (-2 * ε ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)) + B * (1 / 2) ^ b) +
          2 ^ κ' * Real.exp (-((w0 : ℝ) / Fintype.card G'))) *
        (Fintype.card ((Fin B → (κ → G)) × (ι' → ZMod 2)) : ℝ) ^ T * Fintype.card (Fin j → G') := by
  set δ : ℝ := B * Real.exp (-2 * ε ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)) + B * (1 / 2) ^ b with hδdef
  set εf : ℝ := 2 ^ κ' * Real.exp (-((w0 : ℝ) / Fintype.card G')) with hεfdef
  have hδ : 0 ≤ δ := by positivity
  have hεf : 0 ≤ εf := by positivity
  have hTm' : R ≤ κ' + T * finrank (ZMod 2) (Fin B → Fin b → ZMod 2) := by
    rw [finrank_obs]; exact hTm
  have hstage : ∀ W : Submodule (ZMod 2) (ι → ZMod 2), W ≤ V0 → κ' ≤ finrank (ZMod 2) W →
      ((univ.filter fun s : (Fin B → (κ → G)) × (ι' → ZMod 2) =>
        ¬ Function.Surjective ((ostage off D E s).domRestrict W)).card : ℝ) ≤
        δ * Fintype.card ((Fin B → (κ → G)) × (ι' → ZMod 2)) := by
    intro W _ hW
    exact stage_hstage G hs hP D E hint N0 κ' hε h2b hκ W hW
  have hfinal : ∀ W : Submodule (ZMod 2) (ι → ZMod 2), W ≤ V0 → finrank (ZMod 2) W ≤ κ' →
      ((univ.filter fun φ : Fin j → G' => ∃ x ∈ W, x ≠ 0 ∧ ofinal Ec φ x = 0).card : ℝ) ≤
        εf * Fintype.card (Fin j → G') := by
    intro W _ hW
    have h := final_family Ec w0 hEc W
    have hc : (Fintype.card (Fin j → G') : ℝ) = (Fintype.card G' : ℝ) ^ j := by
      rw [Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
    rw [hc]
    have hset : (univ.filter fun φ : Fin j → G' => ∃ x ∈ W, x ≠ 0 ∧ ofinal Ec φ x = 0) =
        univ.filter fun φ : Fin j → G' => ∃ x ∈ W, x ≠ 0 ∧ (fun i => Ec x (i, φ i)) = 0 := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [hset]
    refine h.trans ?_
    have h2 : (2 : ℝ) ^ finrank (ZMod 2) W ≤ 2 ^ κ' := pow_le_pow_right₀ (by norm_num) hW
    have h3 : (0 : ℝ) ≤ Real.exp (-((w0 : ℝ) / Fintype.card G')) * (Fintype.card G' : ℝ) ^ j := by
      positivity
    calc _ ≤ 2 ^ κ' * Real.exp (-((w0 : ℝ) / Fintype.card G')) * (Fintype.card G' : ℝ) ^ j := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right h2 h3
      _ = _ := by rw [hεfdef]
  have key := stack_injective (V := ι → ZMod 2) (Tg := Fin B → Fin b → ZMod 2)
    (S := (Fin B → (κ → G)) × (ι' → ZMod 2)) (T := T) (Fn := Fin j → ZMod 2) (F := Fin j → G')
    V0 (ostage off D E) (ofinal Ec) κ' R δ εf hδ hεf hR hTm'
    (fun W h1 h2 => by convert hstage W h1 h2 using 3; ext; simp) (fun W h1 h2 => by convert hfinal W h1 h2 using 3; ext; simp)
  convert key using 3; ext; simp

end DenseMcsp
