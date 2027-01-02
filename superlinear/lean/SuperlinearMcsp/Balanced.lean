/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Fraction

/-!
# Fractional routing through a uniform middle vertex

A label chooses one row path, one column path and one middle vertex. The
first and second leg use opposite orientations of the column construction.
The two tests of an ordinary edge depend on just its own path.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

variable {V E L R : Type*} [Fintype V] {g h : Graph V E}

def rows (w : V × V → ℝ) (i : V) := ∑ j, w (i, j)
def cols (w : V × V → ℝ) (j : V) := ∑ i, w (i, j)

def portion (w : V × V → ℝ) (P : Routes g L) (Q : Routes h R)
    (b : V × V) (x : L × R × V) :=
  w b * share P (rows w) b.1 x.1 * share Q (cols w) b.2 x.2.1 * (Fintype.card V : ℝ)⁻¹

variable {P : Routes g L} {Q : Routes h R} {w : V × V → ℝ} {a b : V → ℝ} {u v : E → ℝ}

theorem rows_nn (hw : ∀ b, 0 ≤ w b) (i : V) : 0 ≤ rows w i := sum_nonneg fun _ _ ↦ hw _
theorem cols_nn (hw : ∀ b, 0 ≤ w b) (j : V) : 0 ≤ cols w j := sum_nonneg fun _ _ ↦ hw _

theorem row_le (hw : ∀ b, 0 ≤ w b) (i j : V) : w (i, j) ≤ rows w i :=
  single_le_sum (f := fun k ↦ w (i, k)) (fun _ _ ↦ hw _) (mem_univ j)

theorem col_le (hw : ∀ b, 0 ≤ w b) (i j : V) : w (i, j) ≤ cols w j :=
  single_le_sum (f := fun k ↦ w (k, j)) (fun _ _ ↦ hw _) (mem_univ i)

theorem portion_nn (hw : ∀ b, 0 ≤ w b) (P : Routes g L) (Q : Routes h R)
    (b : V × V) (x : L × R × V) : 0 ≤ portion w P Q b x :=
  mul_nonneg (mul_nonneg (mul_nonneg (hw _) (share_nonneg P (rows_nn hw) _ _))
    (share_nonneg Q (cols_nn hw) _ _)) (by positivity)

variable [Fintype L] [Fintype R]

theorem factor_sum (w : V × V → ℝ) (P : Routes g L) (Q : Routes h R)
    (i j : V) (f : L → ℝ) (k : R → ℝ) (t : V → ℝ) :
    (∑ x, portion w P Q (i, j) x * (f x.1 * k x.2.1 * t x.2.2)) =
      w (i, j) * (∑ l, share P (rows w) i l * f l) *
        (∑ q, share Q (cols w) j q * k q) * mean t := by
  simp only [portion, Fintype.sum_prod_type, mean]
  rw [mul_sum (univ : Finset L), sum_mul, sum_mul]
  apply sum_congr rfl
  intro l _
  rw [mul_sum (univ : Finset R), sum_mul]
  apply sum_congr rfl
  intro q _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

variable [Fintype E] [Nonempty V]

omit [Fintype E] in
theorem mean_one : mean (fun _ : V ↦ (1 : ℝ)) = 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 :=
    (show (0 : ℝ) < Fintype.card V by exact_mod_cast Fintype.card_pos).ne'
  simp [mean, hn]

theorem portion_sum (hw : ∀ b, 0 ≤ w b)
    (hp : Supplies P (rows w) a u) (hq : Supplies Q (cols w) b v) (d : V × V) :
    (∑ x, portion w P Q d x) = w d := by
  obtain ⟨i, j⟩ := d
  have he := factor_sum w P Q i j (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [mean_one, mul_one] at he
  rw [he, weighted_sum hp i (hw _) (row_le hw _ _), weighted_sum hq j (hw _) (col_le hw _ _)]

omit [Nonempty V] in
theorem row_price (hw : ∀ b, 0 ≤ w b)
    (hp : Supplies P (rows w) a u) (hq : Supplies Q (cols w) b v)
    (f : Path g → ℝ) (t : V → ℝ) :
    (∑ d, ∑ x, portion w P Q d x * (f (fromVertex P d.1 x.1) * t x.2.2)) =
      (∑ l, P.amount l * f (P.path l)) * mean t := by
  rw [Fintype.sum_prod_type, ← recombine hp, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [rows, sum_mul, sum_mul]
  apply sum_congr rfl
  intro j _
  have he := factor_sum w P Q i j (fun l ↦ f (fromVertex P i l)) (fun _ ↦ 1) t
  simp only [mul_one] at he
  rw [he, mul_right_comm (w (i, j)), weighted_sum hq j (hw _) (col_le hw _ _)]

omit [Nonempty V] in
theorem col_price (hw : ∀ b, 0 ≤ w b)
    (hp : Supplies P (rows w) a u) (hq : Supplies Q (cols w) b v)
    (f : Path h → ℝ) (t : V → ℝ) :
    (∑ d, ∑ x, portion w P Q d x * (f (fromVertex Q d.2 x.2.1) * t x.2.2)) =
      (∑ q, Q.amount q * f (Q.path q)) * mean t := by
  rw [Fintype.sum_prod_type, sum_comm, ← recombine hq, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [cols, sum_mul, sum_mul]
  apply sum_congr rfl
  intro i _
  have he := factor_sum w P Q i j (fun _ ↦ 1) (fun q ↦ f (fromVertex Q j q)) t
  simp only [mul_one, one_mul] at he
  rw [he, weighted_sum hp i (hw _) (row_le hw _ _)]

end SuperlinearMcsp.Flow
