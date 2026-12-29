/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeMerge

set_option linter.unusedSectionVars false

/-!
# Dead copies (twelfth part of `expose`)

After `Plan.inl` no instruction reads a copy, but the copies remain as free nodes and still
read other nodes, which would be counted as readers. Replacing every copy by a constant keeps
the plan valid, minimal and of the same price, and makes the readers of a node exactly the
gates, private gates and the output that read it.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nodes that are copies. -/
def litSet (P : Plan ι) : Finset ℕ := (range P.len).filter fun j => (P.node j).isLit = true

/-- Every copy is replaced by a constant. -/
theorem zero_lits {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι} (hM : Minimal E φ P)
    (hnr : ∀ k < P.len, ∀ z, (P.node k).Uses z → (P.node z).isLit = false)
    (hout : ∀ i, P.out.IsRef i → (P.node i).isLit = false) :
    ∃ P' : Plan ι, Minimal E φ P' ∧ P'.len = P.len ∧ P'.out = P.out ∧ P'.price = P.price ∧
      P'.nPriv = P.nPriv ∧
      (∀ j < P.len, (P.node j).isLit = false → P'.node j = P.node j) ∧
      (∀ j < P.len, (P.node j).isLit = true → P'.node j = .lit (.const false)) := by
  classical
  have hS : litSet P ⊆ range P.len := filter_subset _ _
  let f : ℕ → Instr ι := fun _ => .lit (.const false)
  have hmem : ∀ j, j ∈ litSet P ↔ j < P.len ∧ (P.node j).isLit = true := by
    intro j; simp [litSet]
  have hvalid : (P.over (litSet P) f).Valid :=
    Plan.valid_over hM.1 fun k _ => by simp [f, Instr.Below, Lit.Below]
  have hcost : ∑ k ∈ litSet P, (P.node k).cost = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have := ((hmem k).1 hk).2
    cases hn : P.node k <;> simp_all [Instr.isLit, Instr.cost]
  have hpriv : ∑ k ∈ litSet P, (P.node k).isPriv = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have := ((hmem k).1 hk).2
    cases hn : P.node k <;> simp_all [Instr.isLit, Instr.isPriv]
  have hfc : ∑ k ∈ litSet P, (f k).cost = 0 := sum_eq_zero fun k _ => rfl
  have hfp : ∑ k ∈ litSet P, (f k).isPriv = 0 := sum_eq_zero fun k _ => rfl
  have hprice : (P.over (litSet P) f).price = P.price := by
    have := Plan.tot_over Instr.cost P hS f
    rw [Plan.price_eq, Plan.price_eq]
    omega
  have hnPriv : (P.over (litSet P) f).nPriv = P.nPriv := by
    have := Plan.tot_over Instr.isPriv P hS f
    unfold Plan.nPriv
    omega
  have hcomp : (P.over (litSet P) f).Computes E φ := by
    intro X hX v hv
    obtain ⟨w, hw⟩ := Plan.exists_holds hM.1 X
    let w' : ℕ → Bool := fun j => if j < P.len ∧ (P.node j).isLit = true then false else w j
    have hw' : (P.over (litSet P) f).Holds X w' := by
      intro j hj0
      have hj : j < P.len := hj0
      by_cases hl : (P.node j).isLit = true
      · have hjS : j ∈ litSet P := (hmem j).2 ⟨hj, hl⟩
        rw [Plan.over_node_of_mem _ hjS]
        simp [w', hl, f, Instr.eval, Lit.eval, hj]
      · have hl' : (P.node j).isLit = false := by simpa using hl
        have hjS : j ∉ litSet P := fun h => hl ((hmem j).1 h).2
        rw [Plan.over_node_of_not_mem _ hjS]
        have e : w' j = w j := by simp [w', hl]
        rw [e, hw j hj]
        refine Instr.eval_congr_uses fun i hi => ?_
        have hil := hnr j hj i hi
        have hib : i < P.len := Instr.lt_of_uses (hM.1.1 j hj) hi |>.trans hj
        simp [w', hil]
    have hvw := Plan.holds_unique hvalid hv hw'
    have := hM.2.1 X hX w hw
    show P.out.eval v = φ X
    rw [← this]
    refine Lit.eval_congr_ref fun i hi => ?_
    have hib : i < P.len := Lit.lt_of_isRef hM.1.2 hi
    rw [hvw i hib]
    simp [w', hout i hi]
  refine ⟨P.over (litSet P) f, ⟨hvalid, hcomp, fun Q hQ hQc => ?_⟩, rfl, rfl, hprice, hnPriv,
    fun j hj hl => ?_, fun j hj hl => ?_⟩
  · rw [hprice, hnPriv]; exact hM.2.2 Q hQ hQc
  · have : j ∉ litSet P := fun h => by have := ((hmem j).1 h).2; simp_all
    exact Plan.over_node_of_not_mem _ this f
  · exact Plan.over_node_of_mem _ ((hmem j).2 ⟨hj, hl⟩) f

end DenseMcsp
