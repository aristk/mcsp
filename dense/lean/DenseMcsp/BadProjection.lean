/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Orth
import DenseMcsp.RankStep

set_option linter.unusedSectionVars false

/-!
# Failure of a random projection onto a subspace (§4.2, "Reusing one matrix")

If for every `v ≠ 0` the vector `H_zᵀ v` is uniform in `z`, then `H_z` maps a subspace `U` of
dimension `d` onto `𝔽₂^b` except for a fraction `2^{b-d}` of the `z`.
-/

namespace DenseMcsp

open Finset Module Matrix

variable {L : Type} [Fintype L] [DecidableEq L] {b : ℕ}

/-- If `H` does not map `U` onto `𝔽₂^b`, some nonzero `v` has `Hᵀ v ⟂ U`. -/
theorem exists_perp_of_not_onto (U : Submodule (ZMod 2) (L → ZMod 2))
    (H : Matrix (Fin b) L (ZMod 2))
    (hn : ¬ ∀ w : Fin b → ZMod 2, ∃ u ∈ U, H.mulVec u = w) :
    ∃ v : Fin b → ZMod 2, v ≠ 0 ∧ Hᵀ.mulVec v ∈ perp U := by
  classical
  by_contra hcon
  push Not at hcon
  apply hn
  have htop : U.map H.mulVecLin = ⊤ := by
    apply eq_top_of_dual
    intro f hf
    by_contra hf0
    set v : Fin b → ZMod 2 := fun i => f (Pi.single i 1) with hv
    have hfv : ∀ w, f w = v ⬝ᵥ w := by
      intro w
      have hw : w = ∑ i, w i • (Pi.single i 1 : Fin b → ZMod 2) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw]
      simp [map_sum, hv, dotProduct, mul_comm]
    have hv0 : v ≠ 0 := by
      intro h0
      apply hf0
      refine LinearMap.ext fun w => ?_
      rw [hfv, h0]; simp
    apply hcon v hv0
    unfold perp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro u hu
    have h1 := hf (H.mulVec u) ⟨u, hu, rfl⟩
    rw [hfv] at h1
    rw [dotProduct_mulVec] at h1
    rw [mulVec_transpose]
    exact h1
  intro w
  have : w ∈ U.map H.mulVecLin := by rw [htop]; trivial
  obtain ⟨u, hu, hw⟩ := this
  exact ⟨u, hu, hw⟩

section Union

variable {Z : Type} [AddCommGroup Z] [Fintype Z]

/-- Fraction of `z` for which `H_z U ≠ 𝔽₂^b`: at most `2^{b-d}`, when each `H_zᵀ v`
(`v ≠ 0`) is an onto additive function of `z`. -/
theorem bad_projection (U : Submodule (ZMod 2) (L → ZMod 2)) (H : Z → Matrix (Fin b) L (ZMod 2))
    (g : (Fin b → ZMod 2) → Z →+ (L → ZMod 2))
    (hg : ∀ v, v ≠ 0 → ∀ z, (H z)ᵀ.mulVec v = g v z)
    (hs : ∀ v, v ≠ 0 → Function.Surjective (g v)) :
    (open Classical in (univ.filter fun z : Z => ¬ ∀ w : Fin b → ZMod 2,
        ∃ u ∈ U, (H z).mulVec u = w).card) * 2 ^ finrank (ZMod 2) U ≤
      2 ^ b * Fintype.card Z := by
  classical
  have hsub : (univ.filter fun z : Z => ¬ ∀ w : Fin b → ZMod 2, ∃ u ∈ U, (H z).mulVec u = w) ⊆
      (univ.filter fun v : Fin b → ZMod 2 => v ≠ 0).biUnion fun v =>
        univ.filter fun z : Z => g v z ∈ perp U := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hz ⊢
    obtain ⟨v, hv0, hv⟩ := exists_perp_of_not_onto U (H z) hz
    exact ⟨v, hv0, by rw [← hg v hv0 z]; exact hv⟩
  have hone : ∀ v, v ≠ 0 → (univ.filter fun z : Z => g v z ∈ perp U).card * 2 ^ finrank (ZMod 2) U =
      Fintype.card Z := by
    intro v hv
    have h1 := preimage_card_of_surj (g v) (hs v hv) (perp U)
    have h2 := card_perp_mul U
    have hG : Fintype.card (L → ZMod 2) = 2 ^ Fintype.card L := by
      rw [Fintype.card_fun, ZMod.card]
    rw [hG] at h1
    have h3 : (univ.filter fun z : Z => g v z ∈ perp U).card * 2 ^ finrank (ZMod 2) U *
        (perp U).card = Fintype.card Z * (perp U).card := by
      calc _ = (univ.filter fun z : Z => g v z ∈ perp U).card * ((perp U).card *
            2 ^ finrank (ZMod 2) U) := by ring
        _ = _ := by rw [h2, h1]; ring
    have hpos : 0 < (perp U).card := by
      rw [Finset.card_pos]
      exact ⟨0, by simp [perp]⟩
    exact Nat.eq_of_mul_eq_mul_right hpos h3
  calc _ ≤ ((univ.filter fun v : Fin b → ZMod 2 => v ≠ 0).biUnion fun v =>
          univ.filter fun z : Z => g v z ∈ perp U).card * 2 ^ finrank (ZMod 2) U :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ v ∈ univ.filter (fun v : Fin b → ZMod 2 => v ≠ 0),
          (univ.filter fun z : Z => g v z ∈ perp U).card) * 2 ^ finrank (ZMod 2) U :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ v ∈ univ.filter (fun v : Fin b → ZMod 2 => v ≠ 0), Fintype.card Z := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v hv => hone v (by simpa using hv)
    _ ≤ ∑ _v : Fin b → ZMod 2, Fintype.card Z :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = 2 ^ b * Fintype.card Z := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
          smul_eq_mul]

end Union

end DenseMcsp
