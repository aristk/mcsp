/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SlotCost

/-!
# Integer restoration with a finite choice of complete routes

The graph, its slot labels, the denominator and the family of integer
templates are fixed before the integer demand matrix is given. The index of
a template and the number of copies determine all widths. Uniform legs
are charged as in Section 12.1, with one slot for each edge of a shift test.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Price PaddedRouting Templates Finset
open scoped Classical

universe u v
variable {V : Type u} [Fintype V] {τ : Fin 48 → Equiv.Perm V}

/-- One orientation and a finite list of paths for one side of the matrix. -/
structure Allocation (τ : Fin 48 → Equiv.Perm V) (a : V → ℝ) where
  current : Fin 48 × V → ℝ
  Index : Type u
  [finite : Fintype Index]
  paths : Routes (orient (permGraph τ) current) Index
  accounts : Supplies paths a (fun _ ↦ mean a) (fun e ↦ |current e|)
  bound : volume beta (fun e ↦ |current e|) ≤ 2 ^ 92 * volume beta a

attribute [instance] Allocation.finite

structure Schedule (τ : Fin 48 → Equiv.Perm V) (w : V × V → ℝ) where
  left : Allocation τ (rows w)
  right : Allocation τ (cols w)

variable {w : V × V → ℝ}

abbrev labels (s : Schedule τ w) := Label s.left.Index s.right.Index V

abbrev slots (U : Type v) (s : Schedule τ w) :=
  incidence U s.left.paths s.right.paths

abbrev parts (s : Schedule τ w) := amounts w s.left.paths s.right.paths

variable [Nonempty V]

theorem allocation_exists [DecidableEq V] (h : Spreads τ) {a : V → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Nonempty (Allocation τ a) := by
  obtain ⟨f, I, fi, p, hh, hc⟩ := balancing_paths h a ha
  exact ⟨⟨f, I, p, hh, hc⟩⟩

theorem schedule_exists [DecidableEq V] (h : Spreads τ) (hw : ∀ i, 0 ≤ w i) :
    Nonempty (Schedule τ w) := by
  obtain ⟨l⟩ := allocation_exists h (rows_nn hw)
  obtain ⟨r⟩ := allocation_exists h (cols_nn hw)
  exact ⟨l, r⟩

abbrev Grid (V : Type u) [Fintype V] := Code (Fintype.card V ^ 2) (V × V)
abbrev Book (τ : Fin 48 → Equiv.Perm V) :=
  (a : Grid V) → Schedule τ (entry a)

set_option maxRecDepth 4096

variable {U : Type v} [Fintype U] {B : ℝ}

theorem grid_bound (hB : 1 ≤ B)
    (hu : (Fintype.card U : ℝ) ≤ 2 ^ 11 * B * Fintype.card V)
    (a : Grid V) (s : Schedule τ (entry a)) :
    PaddedRouting.cost beta (slots U s) (parts s) ≤ rate V B * Templates.norm beta a := by
  have hw (i : V × V) : 0 ≤ entry a i := by unfold entry; positivity
  refine (fractional_bound hB hu hw s.left.accounts s.right.accounts
    s.left.bound s.right.bound).trans ?_
  exact mul_le_mul_of_nonneg_left (le_max_right 1 (volume beta (entry a))) (rate_pos (V := V) hB).le

/-- All capacities and physical sizes are natural numbers. The additive
term depends only on the fixed data and the common denominator. -/
def Restores (U : Type v) [Fintype U] (B : ℝ) (s : Book τ) (M : ℕ)
    (q : (a : Grid V) → V × V → Option (labels (s a)) → ℕ) : Prop :=
  0 < M ∧ Fintype.card V ^ 2 ∣ M ∧
  (∀ a b, (∑ i, q a b i) * Fintype.card V ^ 2 = (a b).val * M) ∧
  ∀ d : V × V → ℕ, ∃ (a : Grid V) (n : ℕ),
    n ≤ univ.sup' univ_nonempty d ∧
    (∀ b, d b ≤ (∑ i, q a b i) * n) ∧
    (∑ e, ((bits (slots U (s a)) e (q a) * n : ℕ) : ℝ) ^ beta) ≤
      2 ^ 100 * B * matrixRate V * Templates.energy beta d +
        2 * rate V B * M ^ beta * ↑(Fintype.card V ^ 2 : ℕ)

theorem restoration [DecidableEq V] (h : Spreads τ) (hB : 1 ≤ B)
    (hu : (Fintype.card U : ℝ) ≤ 2 ^ 11 * B * Fintype.card V) :
    ∃ (s : Book τ) (M : ℕ) (q : (a : Grid V) → V × V → Option (labels (s a)) → ℕ),
      Restores U B s M q := by
  have hw (a : Grid V) (i : V × V) : 0 ≤ entry a i := by unfold entry; positivity
  let s : Book τ := fun a ↦ Classical.choice (schedule_exists h (hw a))
  have hc : Fintype.card (V × V) = Fintype.card V ^ 2 := by rw [Fintype.card_prod, sq]
  obtain ⟨M, hM, hd, q, ht, hs⟩ := library (I := fun a ↦ labels (s a))
    Fintype.card_pos hc powers.hb parameters.2.1.le (rate_pos (V := V) hB)
    (fun a ↦ slots U (s a)) (fun a ↦ parts (s a))
    (fun a ↦ amounts_nn (hw a) _ _)
    (fun a ↦ amounts_sum (hw a) (s a).left.accounts (s a).right.accounts)
    (fun a ↦ grid_bound hB hu a (s a))
  refine ⟨s, M, q, hM, hd, ht, ?_⟩
  have he : 64 * rate V B = 2 ^ 100 * B * matrixRate V := by unfold rate; ring
  rw [he] at hs
  exact hs

end SuperlinearMcsp.Flow
