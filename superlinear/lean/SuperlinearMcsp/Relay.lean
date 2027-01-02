/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Channels
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Relaying one bit along each path

A nonempty path compares its input bit with the bit on its first edge,
then relays that bit along the tail. A path of length zero compares the
endpoints at the common vertex. No internal choice is left free.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

variable {V E I : Type*} {g : Graph V E} (R : Type*) [CommSemiring R]

def chain : (l : List E) → Bool → Bool → (Fin l.length → Bool) → R
  | [], x, y, _ => if x = y then 1 else 0
  | _ :: l, x, y, z =>
      (if x = z 0 then 1 else 0) * chain l (z 0) y (fun i ↦ z i.succ)

theorem chain_exact (l : List E) (x y : Bool) (z : Fin l.length → Bool) :
    chain R l x y z =
      if (fun _ ↦ x) = z then (if x = y then 1 else 0) else 0 := by
  induction l generalizing x with
  | nil =>
    have he : (fun _ ↦ x) = z := funext fun i ↦ Fin.elim0 i
    rw [ite_eq_left he, chain]
  | cons a l ih =>
    rw [chain, ih]
    have he : (fun _ ↦ x) = z ↔ x = z 0 ∧ (fun _ ↦ x) = (fun i : Fin l.length ↦ z i.succ) := by
      constructor
      · intro hh
        exact ⟨congrFun hh 0, funext fun i ↦ congrFun hh i.succ⟩
      · rintro ⟨h0, hs⟩
        funext i
        exact Fin.cases h0 (fun j ↦ congrFun hs j) i
    by_cases h : x = z 0
    · rw [ite_eq_left h, one_mul]
      subst x
      exact if_congr (he.trans (and_iff_right rfl)).symm rfl rfl
    · rw [ite_eq_right h, zero_mul, ite_eq_right (fun hl ↦ h (he.mp hl).1)]

theorem chain_sum (l : List E) (x y : Bool) :
    (∑ z, chain R l x y z) = if x = y then 1 else 0 := by
  simp only [chain_exact, Fintype.sum_ite_eq]

abbrev Carried (p : I → Path g) := (i : I) → Fin (p i).edges.length → Bool

variable [Fintype I]

def relay (p : I → Path g) (x y : I → Bool) (z : Carried p) :=
  ∏ i, chain R (p i).edges (x i) (y i) (z i)

theorem relay_exact (p : I → Path g) (x y : I → Bool) :
    (∑ z, relay R p x y z) = if x = y then 1 else 0 := by
  unfold relay
  rw [← Fintype.prod_sum (fun i ↦ chain R (p i).edges (x i) (y i))]
  simp only [chain_sum, Fintype.prod_boole, ← funext_iff]

end SuperlinearMcsp.Flow
