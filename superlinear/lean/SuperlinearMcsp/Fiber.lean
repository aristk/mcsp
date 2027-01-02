/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Nat
import Mathlib.Tactic.Linarith

/-!
# Encoding conditional choices on a finite sample space

For a visible value b, order its possible completions arbitrarily. A sample
can specify its completion by the index in this list. Outside a set of
at most one eighth of the samples the index fits in a fixed range whenever
the mean list length is bounded.
-/

noncomputable section

namespace SuperlinearMcsp.Fiber

open Finset
open scoped Classical

variable {X S A B : Type*}

def set [Fintype X] (f : X → B) (b : B) : Finset X := univ.filter (fun x ↦ f x = b)

theorem mem [Fintype X] {f : X → B} {b : B} {x : X} :
    x ∈ set f b ↔ f x = b := by simp [set]

theorem size [Fintype X] (f : X → B) (b : B) :
    (set f b).card = Fintype.card {x // f x = b} := by rw [Fintype.card_subtype]; rfl

theorem limit [Fintype X] [Fintype A] (f : X → B) (g : X → A)
    (inj : ∀ x y, f x = f y → g x = g y → x = y) (b : B) :
    (set f b).card ≤ Fintype.card A := by
  rw [size]
  apply Fintype.card_le_of_injective (fun x ↦ g x.val)
  intro x y he
  exact Subtype.ext (inj x.val y.val (x.property.trans y.property.symm) he)

theorem count [Fintype X] [Fintype B] (f : X → B) :
    (∑ b, (set f b).card) = Fintype.card X := by
  simp only [set, card_filter]
  rw [sum_comm]
  simp

theorem weighted [Fintype X] [Fintype B] (f : X → B) (k : B → ℕ) :
    (∑ x, k (f x)) = ∑ b, (set f b).card * k b := by
  simp only [set, card_filter, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

variable [Fintype S]

def rank (v : S → B) (s : S) :=
  ((Fintype.equivFin {t // v t = v s}) ⟨s, rfl⟩).val

theorem rank_lt (v : S → B) (s : S) : rank v s < (set v (v s)).card := by
  rw [size]
  exact Fin.isLt _

theorem rank_at (v : S → B) (s : S) (b : B) (he : v s = b) :
    rank v s = ((Fintype.equivFin {t // v t = b}) ⟨s, he⟩).val := by subst b; rfl

theorem decode (v : S → B) (s t : S) (he : v s = v t) (h : rank v s = rank v t) :
    s = t := by
  rw [rank_at v s _ he, rank_at v t _ rfl] at h
  exact congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext h))

variable [Fintype X] [Fintype B]

theorem mean_length (v : S → B) (w : X → S) {q : ℕ}
    (h : ∀ b, (set (v ∘ w) b).card ≤ q) :
    (∑ x, (set v (v (w x))).card) ≤ q * Fintype.card S := by
  change (∑ x, (set v ((v ∘ w) x)).card) ≤ _
  rw [weighted (v ∘ w) (fun b ↦ (set v b).card), ← count v, mul_sum]
  exact sum_le_sum fun b _ ↦ Nat.mul_le_mul_right _ (h b)

/-- A bounded number of labels suffices for all samples outside a small
exceptional set. Agreement of the visible value and label recovers w. -/
theorem encode (v : S → B) (w : X → S) {q C : ℕ} (hc : 0 < C)
    (h : ∀ b, (set (v ∘ w) b).card ≤ q)
    (hr : q * Fintype.card S ≤ C * Fintype.card X) :
    ∃ (bad : Finset X) (label : X → Fin (8 * C)),
      8 * bad.card ≤ Fintype.card X ∧
      ∀ x y, x ∉ bad → y ∉ bad → v (w x) = v (w y) → label x = label y → w x = w y := by
  let bad := univ.filter fun x ↦ 8 * C ≤ rank v (w x)
  let label := fun x ↦ if h : rank v (w x) < 8 * C then
    (⟨rank v (w x), h⟩ : Fin (8 * C)) else ⟨0, by omega⟩
  have small : 8 * bad.card ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_left _ hc
    calc
      _ = ∑ _x ∈ bad, 8 * C := by rw [sum_const, nsmul_eq_mul]; ac_rfl
      _ ≤ ∑ x ∈ bad, (set v (v (w x))).card := by
        apply sum_le_sum
        intro x hx
        exact (mem_filter.mp hx).2.trans (rank_lt v (w x)).le
      _ ≤ ∑ x, (set v (v (w x))).card :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
      _ ≤ _ := (mean_length v w h).trans hr
  have ok (x : X) (hx : x ∉ bad) : (label x).val = rank v (w x) := by
    have hh : rank v (w x) < 8 * C :=
      Nat.lt_of_not_ge fun h ↦ hx (mem_filter.mpr ⟨mem_univ _, h⟩)
    simp only [label, dite_eq_left hh]
  refine ⟨bad, label, small, ?_⟩
  intro x y hx hy he hl
  exact decode v _ _ he ((ok x hx).symm.trans ((congrArg Fin.val hl).trans (ok y hy)))

end SuperlinearMcsp.Fiber
