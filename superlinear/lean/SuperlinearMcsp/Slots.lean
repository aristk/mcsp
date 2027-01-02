/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatrixBound
import SuperlinearMcsp.Templates

/-!
# Ordinary and uniform edges of a complete route

A column path is stored backwards, starting at the destination. The other
two legs go from the end of the row path to a middle vertex and from there
to the end of the column path. The last label of each simplex is a legal
route as well, even when rounding gives it positive mass for the first time.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset PaddedRouting
open scoped Classical

variable {V E L R U : Type*} {g h : Graph V E}

abbrev Slot (E U : Type*) := (E ⊕ E) ⊕ (U ⊕ U)
abbrev Label (L R V : Type*) := L × R × V

structure Via (g h : Graph V E) (b : V × V) where
  left : Path g
  right : Path h
  mid : V
  src : left.first = b.1
  dst : right.first = b.2

def via (P : Routes g L) (Q : Routes h R) (b : V × V) : Option (Label L R V) → Via g h b
  | none => ⟨stay g b.1, stay h b.2, b.1, rfl, rfl⟩
  | some x => ⟨fromVertex P b.1 x.1, fromVertex Q b.2 x.2.1, x.2.2, starts .., starts ..⟩

def mark (j i : V) : ℕ := if i = j then 1 else 0

variable [Fintype V]

def uses {b : V × V} (r : Via g h b) : Slot E U → V × V → ℕ
  | .inl (.inl e), _ => visits r.left e
  | .inl (.inr e), _ => visits r.right e
  | .inr (.inl _), j => Fintype.card V * mark j.1 r.left.last *
      mark j.2 r.mid
  | .inr (.inr _), j => Fintype.card V * mark j.2 r.right.last *
      mark j.1 r.mid

/-- Both copies of the uniform network charge the number of vertices
times the amount on a single ordered pair. Padding takes the maximum. -/
def incidence (U : Type*) (P : Routes g L) (Q : Routes h R) :
    Usage (Slot E U) (V × V) (V × V) (Label L R V) :=
  fun e j b x ↦ uses (via P Q b x) e j

def amounts (w : V × V → ℝ) (P : Routes g L) (Q : Routes h R) :
    Plan (V × V) (Label L R V)
  | _, none => 0
  | b, some x => portion w P Q b x

variable {P : Routes g L} {Q : Routes h R} {w : V × V → ℝ} {a b : V → ℝ} {u v : E → ℝ}

theorem amounts_nn (hw : ∀ i, 0 ≤ w i) (P : Routes g L) (Q : Routes h R)
    (d : V × V) (x : Option (Label L R V)) : 0 ≤ amounts w P Q d x := by
  cases x
  · exact le_rfl
  · exact portion_nn hw _ _ _ _

variable [Fintype L] [Fintype R]

theorem load_via (w : V × V → ℝ) (P : Routes g L) (Q : Routes h R)
    (e : Slot E U) (j : V × V) :
    load (incidence U P Q) e j (amounts w P Q) =
      ∑ d, ∑ x, portion w P Q d x * (uses (via P Q d (some x)) e j : ℝ) := by
  simp only [load, Fintype.sum_option, incidence, amounts, zero_mul, zero_add, mul_comm]

variable [Fintype E] [Nonempty V]

theorem amounts_sum (hw : ∀ i, 0 ≤ w i)
    (hp : Supplies P (rows w) a u) (hq : Supplies Q (cols w) b v) (d : V × V) :
    (∑ i, amounts w P Q d i) = w d := by
  rw [Fintype.sum_option]
  exact (zero_add _).trans (portion_sum hw hp hq d)

theorem load_left (hw : ∀ i, 0 ≤ w i) (hp : Supplies P (rows w) a u)
    (hq : Supplies Q (cols w) b v) (e : E) (j : V × V) :
    load (incidence U P Q) (.inl (.inl e)) j (amounts w P Q) = u e := by
  rw [load_via]
  simpa only [via, uses, mean_one, mul_one, edge_mass hp] using
    row_price hw hp hq (fun p ↦ (visits p e : ℝ)) (fun _ ↦ 1)

theorem load_right (hw : ∀ i, 0 ≤ w i) (hp : Supplies P (rows w) a u)
    (hq : Supplies Q (cols w) b v) (e : E) (j : V × V) :
    load (incidence U P Q) (.inl (.inr e)) j (amounts w P Q) = v e := by
  rw [load_via]
  simpa only [via, uses, mean_one, mul_one, edge_mass hq] using
    col_price hw hp hq (fun p ↦ (visits p e : ℝ)) (fun _ ↦ 1)

def atVertex (j i : V) : ℝ := if i = j then 1 else 0

omit [Nonempty V] in
theorem last_price {c : V → ℝ} (hs : Supplies P c a u) (i : V) :
    (∑ l, P.amount l * atVertex i (P.path l).last) = a i := by
  simpa only [atVertex, mul_ite, mul_one, mul_zero] using last_mass hs i

omit [Nonempty V] [Fintype E] in
theorem mean_at (j : V) : mean (atVertex j) = (Fintype.card V : ℝ)⁻¹ := by
  simp [mean, atVertex]

omit [Fintype V] [Nonempty V] in
private theorem cast_ind (i j : V) :
    (mark j i : ℝ) = atVertex j i := by
  by_cases h : i = j <;> simp [h, atVertex, mark]

theorem load_first_leg (hw : ∀ i, 0 ≤ w i) (hp : Supplies P (rows w) a u)
    (hq : Supplies Q (cols w) b v) (e : U) (j : V × V) :
    load (incidence U P Q) (.inr (.inl e)) j (amounts w P Q) = a j.1 := by
  have he := row_price hw hp hq (fun p ↦ atVertex j.1 p.last) (atVertex j.2)
  rw [last_price hp, mean_at] at he
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [load_via]
  calc
    _ = (Fintype.card V : ℝ) * (∑ d, ∑ x, portion w P Q d x *
        (atVertex j.1 (fromVertex P d.1 x.1).last * atVertex j.2 x.2.2)) := by
      simp only [mul_sum, via, uses, Nat.cast_mul, cast_ind, mul_assoc, mul_comm]
    _ = _ := by rw [he, mul_left_comm, mul_inv_cancel₀ hn, mul_one]

theorem load_second_leg (hw : ∀ i, 0 ≤ w i) (hp : Supplies P (rows w) a u)
    (hq : Supplies Q (cols w) b v) (e : U) (j : V × V) :
    load (incidence U P Q) (.inr (.inr e)) j (amounts w P Q) = b j.2 := by
  have he := col_price hw hp hq (fun p ↦ atVertex j.2 p.last) (atVertex j.1)
  rw [last_price hq, mean_at] at he
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [load_via]
  calc
    _ = (Fintype.card V : ℝ) * (∑ d, ∑ x, portion w P Q d x *
        (atVertex j.2 (fromVertex Q d.2 x.2.1).last * atVertex j.1 x.2.2)) := by
      simp only [mul_sum, via, uses, Nat.cast_mul, cast_ind, mul_assoc, mul_left_comm, mul_comm]
    _ = _ := by rw [he, mul_left_comm, mul_inv_cancel₀ hn, mul_one]

end SuperlinearMcsp.Flow
