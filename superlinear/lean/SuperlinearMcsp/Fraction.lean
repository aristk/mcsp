/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Orient

/-!
# Conditioning a finite route family on its starting vertex

When no mass departs, every conditional fraction is set to zero. A path
whose starting vertex does not match the requested source is replaced by a
length-zero path, so every label remains a legal choice after discretization.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

variable {V E I : Type*} {g : Graph V E} {a b : V → ℝ} {w : E → ℝ} {P : Routes g I}

def fromVertex (P : Routes g I) (i : V) (l : I) :=
  if (P.path l).first = i then P.path l else stay g i

theorem starts (P : Routes g I) (i : V) (l : I) : (fromVertex P i l).first = i := by
  by_cases h : (P.path l).first = i <;> simp [h, fromVertex, stay]

def part (P : Routes g I) (i : V) (l : I) :=
  if (P.path l).first = i then P.amount l else 0

def share (P : Routes g I) (a : V → ℝ) (i : V) (l : I) := part P i l / a i

theorem part_nonneg (P : Routes g I) (i : V) (l : I) : 0 ≤ part P i l := by
  unfold part
  split
  · exact P.nonneg _
  · exact le_rfl

theorem share_nonneg (P : Routes g I) (ha : ∀ i, 0 ≤ a i) (i : V) (l : I) :
    0 ≤ share P a i l :=
  div_nonneg (part_nonneg _ _ _) (ha i)

variable [Fintype I] [Fintype E] [Fintype V]

theorem share_sum (hs : Supplies P a b w) (i : V) (h : 0 < a i) :
    (∑ l, share P a i l) = 1 := by
  simp only [share, div_eq_mul_inv, ← sum_mul, part, first_mass hs, mul_inv_cancel₀ h.ne']

theorem share_paid (hs : Supplies P a b w) (i : V) (l : I) :
    a i * share P a i l = part P i l := by
  by_cases h : a i = 0
  · have hu : part P i l ≤ a i :=
      (single_le_sum (f := part P i) (fun _ _ ↦ part_nonneg _ _ _) (mem_univ l)).trans
        (first_mass hs i).le
    rw [h, zero_mul]
    exact le_antisymm (part_nonneg _ _ _) (hu.trans h.le)
  · exact mul_div_cancel₀ _ h

theorem recombine (hs : Supplies P a b w) (F : Path g → ℝ) :
    (∑ i, a i * ∑ l, share P a i l * F (fromVertex P i l)) =
      ∑ l, P.amount l * F (P.path l) := by
  have he (i : V) (l : I) :
      a i * (share P a i l * F (fromVertex P i l)) =
        if (P.path l).first = i then P.amount l * F (P.path l) else 0 := by
    rw [← mul_assoc, share_paid hs]
    by_cases h : (P.path l).first = i <;> simp [part, fromVertex, h]
  simp only [mul_sum, he]
  rw [sum_comm]
  simp

/-- Only conditional start vertices with a positive entry are ever sampled. -/
theorem weighted_sum (hs : Supplies P a b w) (i : V) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ a i) :
    t * (∑ l, share P a i l) = t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, zero_mul]
  · rw [share_sum hs i (h.trans_le hu), mul_one]

end SuperlinearMcsp.Flow
