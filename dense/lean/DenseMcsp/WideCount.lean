/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideCore

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Counting the slots and the labels of the wide lookup
-/

namespace DenseMcsp

open scoped Classical

/-- The sum of the heights of the classes of all positions: `E + 2h + 4 = 4 · 2^h`. -/
theorem hsum_cls : ∀ h : ℕ, ∑ π : Pos h, hgt (cls h π) + 2 * h + 4 = 4 * 2 ^ h
  | 0 => by
      simp [Pos, hgt, cls]
  | h + 1 => by
      have ih := hsum_cls h
      have e : ∑ π : Pos (h + 1), hgt (cls (h + 1) π) =
          2 * ∑ π : Pos h, hgt (cls h π) + 2 * (h + 1) := by
        have e0 : ∑ π : Pos (h + 1), hgt (cls (h + 1) π) =
            ∑ π : (Pos h ⊕ Pos h) ⊕ Bool, hgt (cls (h + 1) π) := rfl
        rw [e0, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
        simp only [cls, hgt]
        have h1 : (2 * h + 1 + 1) / 2 = h + 1 := by omega
        have h2 : (2 * h + 2 + 1) / 2 = h + 1 := by omega
        rw [h1, h2]; ring
      rw [e, pow_succ]
      omega

theorem card_seg {w x : ℕ} (hx : w ≤ x) :
    Fintype.card (Seg w x) + (4 * 2 ^ w - 2 * w - 4) = (3 * 2 ^ w - 2) * x := by
  have h1 : Fintype.card (Seg w x) = ∑ π : Pos w, (x - hgt (cls w π)) := by
    have e : Fintype.card (Seg w x) = Fintype.card (Σ π : Pos w, Fin (x - hgt (cls w π))) :=
      Fintype.card_congr (Equiv.refl _)
    rw [e, Fintype.card_sigma]
    simp
  have h2 : ∑ π : Pos w, (x - hgt (cls w π)) + ∑ π : Pos w, hgt (cls w π) =
      ∑ π : Pos w, x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro π _
    have := hgt_cls_le w π
    omega
  have h3 : ∑ π : Pos w, x = (3 * 2 ^ w - 2) * x := by
    rw [Finset.sum_const, Finset.card_univ, card_Pos' w, smul_eq_mul]
  have h4 := hsum_cls w
  omega

theorem card_slot {w ℓ₁ ℓ₂ q m : ℕ} :
    Fintype.card (Slot w ℓ₁ ℓ₂ q m) =
      q * (Fintype.card (Seg w ℓ₁) + Fintype.card (Seg w ℓ₂)) + m * Fintype.card (Seg w (ℓ₁ + w)) := by
  have e : Fintype.card (Slot w ℓ₁ ℓ₂ q m) =
      Fintype.card ((Fin q × (Seg w ℓ₁ ⊕ Seg w ℓ₂)) ⊕ (Fin m × Seg w (ℓ₁ + w))) :=
    Fintype.card_congr (Equiv.refl _)
  rw [e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_sum]
  simp only [Fintype.card_fin]

theorem alab_range (w x : ℕ) :
    Alab w x = ∑ i ∈ Finset.range (2 * w + 1), 2 ^ (x - hgt i) :=
  Fin.sum_univ_eq_sum_range (fun i => 2 ^ (x - hgt i)) (2 * w + 1)

/-- The number of labels: `A_x + 2 · 2^(x-w) = 3 · 2^x`. -/
theorem alab_eq {w x : ℕ} (hx : w ≤ x) : Alab w x + 2 * 2 ^ (x - w) = 3 * 2 ^ x := by
  induction w with
  | zero =>
    simp [alab_range, hgt]; ring
  | succ w ih =>
    have ih' := ih (by omega)
    have e : Alab (w + 1) x = Alab w x + 2 * 2 ^ (x - (w + 1)) := by
      rw [alab_range, alab_range, show 2 * (w + 1) + 1 = (2 * w + 1) + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : hgt (2 * w + 1) = w + 1 := by unfold hgt; omega
      have h2 : hgt (2 * w + 1 + 1) = w + 1 := by unfold hgt; omega
      rw [h1, h2]; ring
    have h3 : 2 * 2 ^ (x - w) = 2 * 2 ^ (x - (w + 1)) + 2 * 2 ^ (x - (w + 1)) := by
      have : x - w = (x - (w + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    omega

end DenseMcsp
