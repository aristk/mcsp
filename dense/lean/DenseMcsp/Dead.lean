/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseDistinct

set_option linter.unusedSectionVars false

/-!
# Removing a node that nobody reads

`dead_plan`: if no other node and not the output reads node `m`, then replacing `m` by a
constant keeps the computation and lowers the price by its cost. The valuation of the new
plan is repaired at `m` by `Function.update`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Lit.not_isRef_of_below {l : Lit} {k : ℕ} (h : l.Below k) : ¬ l.IsRef k := by
  cases l with
  | const b => exact fun h => h
  | ref j n => exact fun hh => absurd hh (ne_of_lt h)

theorem Instr.not_uses_of_below {I : Instr ι} {k : ℕ} (h : I.Below k) : ¬ I.Uses k := by
  cases I with
  | source a => exact fun h => h
  | gate o u w =>
    rintro (hu | hw)
    · exact Lit.not_isRef_of_below h.1 hu
    · exact Lit.not_isRef_of_below h.2 hw
  | priv o u a => exact Lit.not_isRef_of_below h
  | lit u => exact Lit.not_isRef_of_below h

theorem dead_plan {φ : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hP : P.Valid) (hc : P.Computes E φ) {m : ℕ} (hm : m < P.len)
    (hun : ∀ k < P.len, k ≠ m → ¬ (P.node k).Uses m) (hout : ¬ P.out.IsRef m) :
    (P.over {m} (fun _ => .lit (.const false))).Valid ∧
      (P.over {m} (fun _ => .lit (.const false))).Computes E φ ∧
      (P.over {m} (fun _ => .lit (.const false))).price + (P.node m).cost = P.price := by
  have hS : ({m} : Finset ℕ) ⊆ range P.len := by
    intro k hk
    rw [mem_singleton] at hk
    rw [mem_range, hk]
    exact hm
  refine ⟨Plan.valid_over hP fun k hk => by simp [Instr.Below, Lit.Below], ?_, ?_⟩
  · intro X hX v hv
    have hH : P.Holds X (Function.update v m ((P.node m).eval X v)) := by
      intro k hk
      by_cases hkm : k = m
      · subst hkm
        rw [Function.update_self, Instr.eval_update (Instr.not_uses_of_below (hP.1 k hk))]
      · rw [Function.update_of_ne hkm]
        have := hv k hk
        rw [Plan.over_node_of_not_mem _ (by simp [hkm])] at this
        rw [this, Instr.eval_update (hun k hk hkm)]
    have := hc X hX _ hH
    rw [Lit.eval_update hout] at this
    exact this
  · have h := Plan.tot_over Instr.cost P hS (fun _ => .lit (.const false))
    rw [sum_singleton, sum_singleton] at h
    have p1 := Plan.price_eq P
    have p2 := Plan.price_eq (P.over {m} (fun _ => .lit (.const false)))
    have d : (Instr.lit (Lit.const false) : Instr ι).cost = 0 := rfl
    omega

end DenseMcsp
