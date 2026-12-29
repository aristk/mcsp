/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

set_option linter.unusedSectionVars false

/-!
# The recurrence for the number of canonical circuit descriptions

`T m k` bounds the number of depth-first descriptions with `k` gates over `m` available wires:
the first operand's cone is described first with `k_a` gates, and the second operand's cone is
described over the `m + k_a` wires that are then available. The bound
`T m k ≤ catalan k * 16^k * (m + k + 2)^(k+1)` is the count of the paper (§5.1).
-/

namespace DenseMcsp

open Finset

/-- The number of descriptions with `k` gates over `m` available wires. -/
def descCount : ℕ → ℕ → ℕ
  | m, 0 => m + 2
  | m, k + 1 => 16 * ∑ i : Fin (k + 1), descCount m i * descCount (m + i) (k - i)
termination_by _ k => k
decreasing_by
  simp_wf
  omega

theorem descCount_zero (m : ℕ) : descCount m 0 = m + 2 := by
  rw [descCount]

theorem descCount_succ (m k : ℕ) :
    descCount m (k + 1) = 16 * ∑ i : Fin (k + 1), descCount m i * descCount (m + i) (k - i) := by
  rw [descCount]

/-- The count of descriptions. -/
theorem descCount_le (k : ℕ) : ∀ m : ℕ,
    descCount m k ≤ catalan k * 16 ^ k * (m + k + 2) ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m
    cases k with
    | zero => simp [descCount_zero]
    | succ k =>
      rw [descCount_succ, catalan_succ, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : (i : ℕ) < k + 1 := i.2
      have h1 := ih i (by omega) m
      have h2 := ih (k - i) (by omega) (m + i)
      calc 16 * (descCount m i * descCount (m + i) (k - i))
          ≤ 16 * ((catalan i * 16 ^ (i : ℕ) * (m + i + 2) ^ ((i : ℕ) + 1)) *
              (catalan (k - i) * 16 ^ (k - i) * (m + i + (k - i) + 2) ^ (k - i + 1))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
        _ ≤ 16 * ((catalan i * 16 ^ (i : ℕ) * (m + (k + 1) + 2) ^ ((i : ℕ) + 1)) *
              (catalan (k - i) * 16 ^ (k - i) * (m + (k + 1) + 2) ^ (k - i + 1))) := by
            refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ ?_)
            · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
            · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = catalan i * catalan (k - i) * 16 ^ (k + 1) * (m + (k + 1) + 2) ^ (k + 1 + 1) := by
            have e1 : (16 : ℕ) ^ (k + 1) = 16 * (16 ^ (i : ℕ) * 16 ^ (k - i)) := by
              rw [← pow_add, show (i : ℕ) + (k - i) = k by omega, pow_succ]; ring
            have e2 : (m + (k + 1) + 2) ^ (k + 1 + 1) =
                (m + (k + 1) + 2) ^ ((i : ℕ) + 1) * (m + (k + 1) + 2) ^ (k - i + 1) := by
              rw [← pow_add]; congr 1; omega
            rw [e1, e2]; ring

/-- A description of a circuit by a depth-first traversal. A leaf is a wire index (an available
input or an earlier gate) or a constant; a node is a gate with two operand descriptions. -/
inductive Desc where
  | leaf : ℕ → Desc
  | node : (Bool → Bool → Bool) → Desc → Desc → Desc
  deriving DecidableEq

/-- The descriptions with `k` gates over `m` available wires: a leaf is one of the `m + 2`
wires and constants; a node describes the first operand with `i` gates and the second operand
over the `m + i` wires then available. -/
def descSet : ℕ → ℕ → Finset Desc
  | m, 0 => (range (m + 2)).image Desc.leaf
  | m, k + 1 => (univ : Finset (Fin (k + 1))).biUnion fun i =>
      ((univ : Finset (Bool → Bool → Bool)) ×ˢ (descSet m i ×ˢ descSet (m + i) (k - i))).image
        fun p => Desc.node p.1 p.2.1 p.2.2
termination_by _ k => k
decreasing_by
  simp_wf
  omega

theorem card_descSet (k : ℕ) : ∀ m : ℕ, (descSet m k).card ≤ descCount m k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m
    cases k with
    | zero =>
      rw [descSet, descCount_zero]
      exact card_image_le.trans (by simp)
    | succ k =>
      rw [descSet, descCount_succ]
      refine (card_biUnion_le).trans ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun i _ => ?_
      have hi : (i : ℕ) < k + 1 := i.2
      refine (card_image_le).trans ?_
      rw [card_product, card_product]
      have hg : (univ : Finset (Bool → Bool → Bool)).card = 16 := by
        simp
      rw [hg]
      calc 16 * ((descSet m i).card * (descSet (m + i) (k - i)).card)
          ≤ 16 * (descCount m i * descCount (m + i) (k - i)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (ih i (by omega) m) (ih (k - i) (by omega) _))

end DenseMcsp
