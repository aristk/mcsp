/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.MissProb
import DenseMcsp.StackInj

set_option linter.unusedSectionVars false

/-!
# The final sample (§4.3, "Finishing the rank construction")

One independent uniform position per block of an intersecting code word: a fixed nonzero word of
weight at least `w0` is missed with probability at most `exp(-w0/|G|)`; a union over the
`2^{dim W}` words of a subspace `W` bounds the failure of injectivity.
-/

namespace DenseMcsp

open Finset Module

variable {ιM : Type} [Fintype ιM] [DecidableEq ιM] {j : ℕ} {G : Type} [Fintype G] [Nonempty G] [DecidableEq G]

open Classical in
theorem final_family (E : (ιM → ZMod 2) → (Fin j × G → ZMod 2)) (w0 : ℕ)
    (hE : ∀ x, x ≠ 0 → w0 ≤ (univ.filter fun p : Fin j × G => E x p ≠ 0).card)
    (W : Submodule (ZMod 2) (ιM → ZMod 2)) :
    ((univ.filter fun φ : Fin j → G =>
        ∃ x ∈ W, x ≠ 0 ∧ (fun i => E x (i, φ i)) = 0).card : ℝ) ≤
      2 ^ finrank (ZMod 2) W * Real.exp (-((w0 : ℝ) / Fintype.card G)) * (Fintype.card G : ℝ) ^ j := by
  set Xs : Finset (ιM → ZMod 2) := univ.filter fun x => x ∈ W ∧ x ≠ 0 with hXs
  let S : (ιM → ZMod 2) → Fin j → Finset G := fun x i => univ.filter fun g => E x (i, g) ≠ 0
  have hsub : (univ.filter fun φ : Fin j → G =>
        ∃ x ∈ W, x ≠ 0 ∧ (fun i => E x (i, φ i)) = 0) ⊆
      Xs.biUnion fun x => univ.filter fun φ : Fin j → G => ∀ i, φ i ∉ S x i := by
    intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    obtain ⟨x, hxW, hx0, hxφ⟩ := hφ
    simp only [Finset.mem_biUnion, hXs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨x, ⟨hxW, hx0⟩, fun i => ?_⟩
    have := congrFun hxφ i
    simpa [S] using this
  have hone : ∀ x ∈ Xs, ((univ.filter fun φ : Fin j → G => ∀ i, φ i ∉ S x i).card : ℝ) ≤
      Real.exp (-((w0 : ℝ) / Fintype.card G)) * (Fintype.card G : ℝ) ^ j := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    have h1 := miss_card (S x)
    have hsumS : ∑ i : Fin j, (S x i).card =
        (univ.filter fun p : Fin j × G => E x p ≠ 0).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [S]
      rw [Finset.card_filter]
    have hw : (w0 : ℝ) ≤ ∑ i : Fin j, ((S x i).card : ℝ) := by
      have := hE x hx'.2
      rw [← hsumS] at this
      exact_mod_cast this
    have hexp : Real.exp (-(∑ i : Fin j, ((S x i).card : ℝ) / Fintype.card G)) ≤
        Real.exp (-((w0 : ℝ) / Fintype.card G)) := by
      apply Real.exp_le_exp.mpr
      have hsd : ∑ i : Fin j, ((S x i).card : ℝ) / Fintype.card G =
          (∑ i : Fin j, ((S x i).card : ℝ)) / Fintype.card G := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      rw [hsd]
      have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
      have := div_le_div_of_nonneg_right hw hG.le
      linarith
    have h2 : Real.exp (-(∑ i : Fin j, ((S x i).card : ℝ) / Fintype.card G)) *
        (Fintype.card G : ℝ) ^ Fintype.card (Fin j) ≤
        Real.exp (-((w0 : ℝ) / Fintype.card G)) * (Fintype.card G : ℝ) ^ j := by
      simp only [Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right hexp (by positivity)
    convert h1.trans h2 using 2
    congr
  have hXcard : (Xs.card : ℝ) ≤ 2 ^ finrank (ZMod 2) W := by
    have hle : Xs.card ≤ Fintype.card W := by
      refine Finset.card_le_card_of_injOn (fun x => if h : x ∈ W then (⟨x, h⟩ : W) else 0)
        (fun x hx => Finset.mem_univ _) ?_
      intro x hx y hy hxy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      simpa [hx'.1, hy'.1] using hxy
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := W)
    rw [ZMod.card] at hc
    exact_mod_cast hle.trans hc.le
  calc _ ≤ (((Xs.biUnion fun x => univ.filter fun φ : Fin j → G => ∀ i, φ i ∉ S x i)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ x ∈ Xs, ((univ.filter fun φ : Fin j → G => ∀ i, φ i ∉ S x i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ Xs, Real.exp (-((w0 : ℝ) / Fintype.card G)) * (Fintype.card G : ℝ) ^ j :=
        Finset.sum_le_sum hone
    _ = (Xs.card : ℝ) * (Real.exp (-((w0 : ℝ) / Fintype.card G)) * (Fintype.card G : ℝ) ^ j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ finrank (ZMod 2) W * (Real.exp (-((w0 : ℝ) / Fintype.card G)) *
          (Fintype.card G : ℝ) ^ j) := by
        exact mul_le_mul_of_nonneg_right hXcard (by positivity)
    _ = _ := by ring

end DenseMcsp
