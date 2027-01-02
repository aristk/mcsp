/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.GateTrace
import SuperlinearMcsp.UniformLeg
import Mathlib.Algebra.BigOperators.Fin

/-!
# From a Boolean parity test to the exact field-valued routing test

A private assignment comprises the guessed bits and the forced gate trace.
This is the same budget charged in the finite search at the first length.
-/

namespace SuperlinearMcsp.TestField

open Router Research.B2

def value (x : Bool) : ZMod 2 := if x then 1 else 0

theorem addition (x y : Bool) : value (x ^^ y) = value x + value y := by
  cases x <;> cases y <;> decide

theorem assignment_sum (n : ℕ) (g : List Bool → Bool) :
    (∑ z : Fin n → Bool, value (g (List.ofFn z))) = value (Parity.sumBits n g) := by
  induction n generalizing g with
  | zero =>
    simp [Parity.sumBits]
  | succ n ih =>
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)
    rw [← Equiv.sum_comp e (fun z ↦ value (g (List.ofFn z))), Fintype.sum_prod_type,
      Fintype.sum_bool, Parity.sumBits, addition, add_comm]
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ih (fun z ↦ g (false :: z)), ih (fun z ↦ g (true :: z))]

variable {H r : ℕ}

def trace (c : Circuit (inputs H + r)) (s : Instance H)
    (z : Fin (r + c.cost) → Bool) :=
  let u := List.ofFn z
  value (GateTrace.check c
    (fun i ↦ (pack s ++ u.take r).getD i.val false) (u.drop r))

theorem exact (c : Circuit (inputs H + r))
    (hf : Enumeration.Exact (inputs H) r c (Router.check H)) :
    ShiftLeg.Exact (trace c) := by
  intro s
  let g (u : List Bool) := GateTrace.check c
    (fun i ↦ (pack s ++ u.take r).getD i.val false) (u.drop r)
  refine (assignment_sum (r + c.cost) g).trans ?_
  unfold g
  rw [GateTrace.parity_test c, hf (pack s) (pack_length s)]
  rfl

theorem of_feasible {cap : ℕ} (h : Enumeration.Feasible (inputs H) cap (Router.check H)) :
    ∃ (r : ℕ) (c : Circuit (inputs H + r)),
      inputs H + r + c.cost ≤ cap ∧ ShiftLeg.Exact (trace c) := by
  obtain ⟨r, c, hc, he⟩ := h
  exact ⟨r, c, hc, exact c he⟩

end SuperlinearMcsp.TestField
