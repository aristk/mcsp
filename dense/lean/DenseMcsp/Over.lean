/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CaseSource

set_option linter.unusedSectionVars false

/-!
# Replacing several nodes at once

`Plan.over P S f` replaces every node `k ∈ S` by `f k`. All the remaining cases of §3 are
written with it: each step removes or simplifies a handful of nodes at once.

* `Plan.tot_over`: the change of a weight is the sum of the changes at the nodes of `S`.
* `Plan.valid_over`: the new nodes refer only to smaller numbers.
* `Plan.computes_over`: the new plan computes `f` on a smaller cell as soon as every
  replaced node keeps its value on that cell.
* `Minimal.improve_over`: such a replacement on the cell itself contradicts minimality
  if the pair (price, private gates) drops.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Plan.over (P : Plan ι) (S : Finset ℕ) (f : ℕ → Instr ι) : Plan ι :=
  { P with node := fun k => if k ∈ S then f k else P.node k }

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem Plan.over_len (P : Plan ι) (S : Finset ℕ) (f : ℕ → Instr ι) :
    (P.over S f).len = P.len := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem Plan.over_out (P : Plan ι) (S : Finset ℕ) (f : ℕ → Instr ι) :
    (P.over S f).out = P.out := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem Plan.over_node_of_mem (P : Plan ι) {S : Finset ℕ} {k : ℕ} (h : k ∈ S)
    (f : ℕ → Instr ι) : (P.over S f).node k = f k := by
  simp [Plan.over, h]

omit [Fintype ι] [DecidableEq ι] in
theorem Plan.over_node_of_not_mem (P : Plan ι) {S : Finset ℕ} {k : ℕ} (h : k ∉ S)
    (f : ℕ → Instr ι) : (P.over S f).node k = P.node k := by
  simp [Plan.over, h]

omit [Fintype ι] [DecidableEq ι] in
theorem Plan.tot_over (g : Instr ι → ℕ) (P : Plan ι) {S : Finset ℕ} (hS : S ⊆ range P.len)
    (f : ℕ → Instr ι) :
    (P.over S f).tot g + ∑ k ∈ S, g (P.node k) = P.tot g + ∑ k ∈ S, g (f k) := by
  simp only [Plan.tot, Plan.over_len]
  have h1 := sum_sdiff hS (f := fun k => g ((P.over S f).node k))
  have h2 := sum_sdiff hS (f := fun k => g (P.node k))
  have h3 : ∑ k ∈ range P.len \ S, g ((P.over S f).node k) =
      ∑ k ∈ range P.len \ S, g (P.node k) :=
    sum_congr rfl fun k hk => by rw [Plan.over_node_of_not_mem _ (mem_sdiff.1 hk).2]
  have h4 : ∑ k ∈ S, g ((P.over S f).node k) = ∑ k ∈ S, g (f k) :=
    sum_congr rfl fun k hk => by rw [Plan.over_node_of_mem _ hk]
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem Plan.valid_over {P : Plan ι} (hP : P.Valid) {S : Finset ℕ} {f : ℕ → Instr ι}
    (hf : ∀ k ∈ S, (f k).Below k) : (P.over S f).Valid := by
  refine ⟨fun k hk => ?_, hP.2⟩
  by_cases hkS : k ∈ S
  · rw [Plan.over_node_of_mem _ hkS]
    exact hf k hkS
  · rw [Plan.over_node_of_not_mem _ hkS]
    exact hP.1 k hk

omit [DecidableEq ι] in
theorem Plan.computes_over {P : Plan ι} {E E' : System ι} {φ : (ι → Bool) → Bool}
    (hc : P.Computes E φ) (sub : ∀ X, InCell E' X → InCell E X) {S : Finset ℕ}
    (f : ℕ → Instr ι)
    (h : ∀ X, InCell E' X → ∀ v, (P.over S f).Holds X v → ∀ k ∈ S,
      (P.node k).eval X v = (f k).eval X v) : (P.over S f).Computes E' φ := by
  intro X hX v hv
  have hH : P.Holds X v := by
    intro k hk
    by_cases hkS : k ∈ S
    · have := hv k hk
      rw [Plan.over_node_of_mem _ hkS] at this
      rw [this, h X hX v hv k hkS]
    · have := hv k hk
      rw [Plan.over_node_of_not_mem _ hkS] at this
      exact this
  exact hc X (sub X hX) v hH

omit [DecidableEq ι] in
theorem Minimal.improve_over {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}
    (hM : Minimal E φ P) {S : Finset ℕ} (hS : S ⊆ range P.len) (g : ℕ → Instr ι)
    (hB : ∀ k ∈ S, (g k).Below k) (hc : (P.over S g).Computes E φ)
    (hlt : ∑ k ∈ S, (g k).cost < ∑ k ∈ S, (P.node k).cost ∨
      (∑ k ∈ S, (g k).cost = ∑ k ∈ S, (P.node k).cost ∧
        ∑ k ∈ S, (g k).isPriv < ∑ k ∈ S, (P.node k).isPriv)) : False := by
  have hv := Plan.valid_over hM.1 hB
  have hp := Plan.tot_over Instr.cost P hS g
  have hq := Plan.tot_over Instr.isPriv P hS g
  have h := hM.2.2 _ hv hc
  rw [Plan.price_eq, Plan.price_eq] at h
  unfold Plan.nPriv at h
  omega

/-! ### Literals -/

/-- The literal complemented by `c`. -/
def Lit.neg : Lit → Bool → Lit
  | .const b, c => .const (xor b c)
  | .ref j n, c => .ref j (xor n c)

theorem Lit.eval_neg (l : Lit) (c : Bool) (v : ℕ → Bool) :
    (l.neg c).eval v = xor (l.eval v) c := by
  cases l with
  | const b => rfl
  | ref j n => simp [Lit.neg, Lit.eval]

theorem Lit.below_neg {l : Lit} {k : ℕ} (h : l.Below k) (c : Bool) : (l.neg c).Below k := by
  cases l with
  | const b => trivial
  | ref j n => exact h

set_option maxRecDepth 100000 in
theorem gate_fix_left : ∀ (o : Research.B2.Gate) (c : Bool),
    (∃ k, ∀ p, o c p = k) ∨ (∃ k, ∀ p, o c p = xor p k) := by
  decide

set_option maxRecDepth 100000 in
theorem gate_fix_right : ∀ (o : Research.B2.Gate) (c : Bool),
    (∃ k, ∀ p, o p c = k) ∨ (∃ k, ∀ p, o p c = xor p k) := by
  decide

/-- A gate that reads node `j`, whose value is known, is a literal. -/
theorem gate_fix_simp {r j : ℕ} {o : Research.B2.Gate} {u w : Lit} (bj t : Bool)
    (hB : (Instr.gate o u w : Instr ι).Below r) (h : u = .ref j t ∨ w = .ref j t) :
    ∃ l : Lit, l.Below r ∧ ∀ (X : ι → Bool) (v : ℕ → Bool), v j = bj →
      (Instr.gate o u w : Instr ι).eval X v = l.eval v := by
  rcases h with rfl | rfl
  · have hw : w.Below r := hB.2
    rcases gate_fix_left o (xor bj t) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨.const k, trivial, fun X v hv => ?_⟩
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _
    · refine ⟨w.neg k, Lit.below_neg hw k, fun X v hv => ?_⟩
      rw [Lit.eval_neg]
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _
  · have hu : u.Below r := hB.1
    rcases gate_fix_right o (xor bj t) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨.const k, trivial, fun X v hv => ?_⟩
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _
    · refine ⟨u.neg k, Lit.below_neg hu k, fun X v hv => ?_⟩
      rw [Lit.eval_neg]
      simp only [Instr.eval, Lit.eval, hv]
      exact hk _

end DenseMcsp
