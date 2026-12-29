/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Reorder
import DenseMcsp.ExposeTree
import DenseMcsp.ExposeRank
import DenseMcsp.Affine

set_option linter.unusedSectionVars false

/-!
# Value-preserving rewrites (fifth part of `expose`)

`reverse_plan` replaces the nodes in `S` by new instructions that recompute the same values,
possibly from nodes with larger numbers. If the new dependencies are acyclic (a rank), and the
price and the number of private gates do not change, the result is a valid plan with the same
price that computes whatever the original plan computed.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reverse_plan (P : Plan ι) (hP : P.Valid) {S : Finset ℕ} (hS : S ⊆ range P.len)
    (g : ℕ → Instr ι)
    (hval : ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v → ∀ j ∈ S, (g j).eval X v = v j)
    (hprice : ∑ j ∈ S, (g j).cost = ∑ j ∈ S, (P.node j).cost)
    (hpriv : ∑ j ∈ S, (g j).isPriv = ∑ j ∈ S, (P.node j).isPriv)
    (rk : ℕ → ℕ)
    (hinj : ∀ i < P.len, ∀ j < P.len, rk i = rk j → i = j)
    (hacy : ∀ j < P.len, ∀ i, ((P.over S g).node j).Uses i → i < P.len ∧ rk i < rk j) :
    ∃ Q : Plan ι, Q.Valid ∧ Q.len = P.len ∧ Q.price = P.price ∧ Q.nPriv = P.nPriv ∧
      ∀ (E : System ι) (φ : (ι → Bool) → Bool), P.Computes E φ → Q.Computes E φ := by
  have hout : ∀ i, (P.over S g).out.IsRef i → i < (P.over S g).len := by
    intro i hi
    have hb := hP.2
    simp only [Plan.over_out, Plan.over_len] at hi ⊢
    cases h : P.out with
    | const b => rw [h] at hi; exact absurd hi (by simp [Lit.IsRef])
    | ref j s =>
      rw [h] at hi hb
      have : i = j := by simpa [Lit.IsRef] using hi.symm
      subst this
      exact hb
  obtain ⟨Q, hQv, hQl, hQp, hQn, hQc⟩ :=
    Plan.reorder (P.over S g) rk (by simpa using hinj) (by simpa using hacy) hout
  refine ⟨Q, hQv, by simpa using hQl, ?_, ?_, fun E φ hc => hQc E φ ?_⟩
  · rw [hQp]
    have h1 := Plan.tot_over Instr.cost P hS g
    have h2 : (P.over S g).price = (P.over S g).tot Instr.cost := rfl
    have h3 : P.price = P.tot Instr.cost := rfl
    rw [h2, h3]
    omega
  · rw [hQn]
    have h1 := Plan.tot_over Instr.isPriv P hS g
    have h2 : (P.over S g).nPriv = (P.over S g).tot Instr.isPriv := rfl
    have h3 : P.nPriv = P.tot Instr.isPriv := rfl
    rw [h2, h3]
    omega
  · intro X hX v hv
    obtain ⟨v0, hv0⟩ := Plan.exists_holds hP X
    have hQ0 : ∀ j < (P.over S g).len, v0 j = ((P.over S g).node j).eval X v0 := by
      intro j hj
      simp only [Plan.over_len] at hj
      by_cases hjS : j ∈ S
      · rw [Plan.over_node_of_mem _ hjS, hval X v0 hv0 j hjS]
      · rw [Plan.over_node_of_not_mem _ hjS]
        exact hv0 j hj
    have hq : ∀ j < (P.over S g).len, v j = v0 j :=
      holds_unique_rank (P.over S g) rk (by simpa using hacy) hv hQ0
    have := hc X hX v0 hv0
    rw [Plan.over_out] at *
    rw [← this]
    exact Lit.eval_congr_ref fun i hi => hq i (hout i hi)

end DenseMcsp
