/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Assembly

set_option linter.unusedSectionVars false

/-!
# Editing plans and minimal plans

`Plan.set P j I` replaces node `j` by `I`. `Plan.tot` adds a weight over all nodes, and
`tot_set` says how it changes. `set_computes` is the semantic correctness test for a
replacement on a smaller cell. A plan is `Minimal` when no valid plan for the same cell and
function has a smaller `(price, number of private gates)` in the lexicographic order. Every
rewrite of §3 that saves something is then ruled out by `Minimal.improve`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Replace node `j` by `I`. -/
def Plan.set (P : Plan ι) (j : ℕ) (I : Instr ι) : Plan ι :=
  { P with node := Function.update P.node j I }

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem Plan.set_len (P : Plan ι) (j : ℕ) (I : Instr ι) : (P.set j I).len = P.len := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem Plan.set_out (P : Plan ι) (j : ℕ) (I : Instr ι) : (P.set j I).out = P.out := rfl

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem Plan.set_node_self (P : Plan ι) (j : ℕ) (I : Instr ι) :
    (P.set j I).node j = I := Function.update_self _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem Plan.set_node_ne (P : Plan ι) {j k : ℕ} (h : k ≠ j) (I : Instr ι) :
    (P.set j I).node k = P.node k := Function.update_of_ne h _ _

/-- The total weight `g` of the nodes. -/
def Plan.tot (g : Instr ι → ℕ) (P : Plan ι) : ℕ := ∑ j ∈ range P.len, g (P.node j)

omit [DecidableEq ι] in
theorem Plan.tot_set (g : Instr ι → ℕ) (P : Plan ι) {j : ℕ} (hj : j < P.len) (I : Instr ι) :
    (P.set j I).tot g + g (P.node j) = P.tot g + g I := by
  have hm : j ∈ range P.len := mem_range.2 hj
  have e1 : (P.set j I).tot g = g I + ∑ k ∈ (range P.len).erase j, g (P.node k) := by
    unfold Plan.tot
    rw [Plan.set_len, ← add_sum_erase _ _ hm, Plan.set_node_self]
    congr 1
    exact sum_congr rfl fun k hk => by rw [Plan.set_node_ne _ (ne_of_mem_erase hk)]
  have e2 : P.tot g = g (P.node j) + ∑ k ∈ (range P.len).erase j, g (P.node k) := by
    unfold Plan.tot
    exact (add_sum_erase _ _ hm).symm
  omega

/-- The indicator of a private gate. -/
def Instr.isPriv : Instr ι → ℕ
  | .priv _ _ _ => 1
  | _ => 0

/-- The number of private gates. -/
def Plan.nPriv (P : Plan ι) : ℕ := P.tot Instr.isPriv

omit [DecidableEq ι] in
theorem Plan.price_eq (P : Plan ι) : P.price = P.tot Instr.cost := rfl

omit [DecidableEq ι] in
theorem Plan.set_valid {P : Plan ι} (hP : P.Valid) {j : ℕ} (hj : j < P.len) {I : Instr ι}
    (hI : I.Below j) : (P.set j I).Valid := by
  refine ⟨fun k hk => ?_, hP.2⟩
  by_cases hkj : k = j
  · subst hkj
    simpa using hI
  · rw [Plan.set_node_ne _ hkj]
    exact hP.1 k hk

/-- Replacing a node on a smaller cell, where the new node has the same value. -/
theorem Plan.set_computes {P : Plan ι} {E E' : System ι} {f : (ι → Bool) → Bool}
    (hc : P.Computes E f) (sub : ∀ X, InCell E' X → InCell E X) {j : ℕ} (hj : j < P.len)
    (I : Instr ι)
    (hI : ∀ X, InCell E' X → ∀ v, (P.set j I).Holds X v →
      (P.node j).eval X v = I.eval X v) : (P.set j I).Computes E' f := by
  intro X hX v hv
  have hH : P.Holds X v := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj
      have := hv k hk
      rw [Plan.set_node_self] at this
      rw [this, hI X hX v hv]
    · have := hv k hk
      rw [Plan.set_node_ne _ hkj] at this
      exact this
  exact hc X (sub X hX) v hH

/-- A plan is minimal for `f` on `E` in the order `(price, number of private gates)`. -/
def Minimal (E : System ι) (f : (ι → Bool) → Bool) (P : Plan ι) : Prop :=
  P.Valid ∧ P.Computes E f ∧ ∀ Q : Plan ι, Q.Valid → Q.Computes E f →
    P.price < Q.price ∨ (P.price = Q.price ∧ P.nPriv ≤ Q.nPriv)

/-- Every valid plan is dominated by a minimal one. -/
theorem exists_minimal (E : System ι) (f : (ι → Bool) → Bool) (P₀ : Plan ι) (hv : P₀.Valid)
    (hc : P₀.Computes E f) : ∃ P, Minimal E f P ∧ P.price ≤ P₀.price := by
  classical
  have h1 : ∃ p, ∃ Q : Plan ι, Q.Valid ∧ Q.Computes E f ∧ Q.price = p := ⟨_, P₀, hv, hc, rfl⟩
  obtain ⟨Q₁, hQ₁v, hQ₁c, hQ₁p⟩ := Nat.find_spec h1
  have hmin : ∀ Q : Plan ι, Q.Valid → Q.Computes E f → Nat.find h1 ≤ Q.price :=
    fun Q hQv hQc => Nat.find_min' h1 ⟨Q, hQv, hQc, rfl⟩
  have h2 : ∃ q, ∃ Q : Plan ι, Q.Valid ∧ Q.Computes E f ∧ Q.price = Nat.find h1 ∧
      Q.nPriv = q := ⟨_, Q₁, hQ₁v, hQ₁c, hQ₁p, rfl⟩
  obtain ⟨Q₂, hQ₂v, hQ₂c, hQ₂p, hQ₂q⟩ := Nat.find_spec h2
  refine ⟨Q₂, ⟨hQ₂v, hQ₂c, fun Q hQv hQc => ?_⟩, ?_⟩
  · rcases (hmin Q hQv hQc).lt_or_eq with hlt | heq
    · exact Or.inl (by rw [hQ₂p]; exact hlt)
    · refine Or.inr ⟨by rw [hQ₂p]; exact heq, ?_⟩
      rw [hQ₂q]
      exact Nat.find_min' h2 ⟨Q, hQv, hQc, heq.symm, rfl⟩
  · rw [hQ₂p]
    exact hmin P₀ hv hc

/-- A rewrite that lowers the price, or keeps it and lowers the number of private gates,
    contradicts minimality. -/
theorem Minimal.improve {E : System ι} {f : (ι → Bool) → Bool} {P : Plan ι}
    (hM : Minimal E f P) {j : ℕ} (hj : j < P.len) (I : Instr ι) (hB : I.Below j)
    (hc : (P.set j I).Computes E f)
    (hlt : I.cost < (P.node j).cost ∨
      (I.cost = (P.node j).cost ∧ I.isPriv < (P.node j).isPriv)) : False := by
  have hv := Plan.set_valid hM.1 hj hB
  have hp := Plan.tot_set Instr.cost P hj I
  have hq := Plan.tot_set Instr.isPriv P hj I
  have h := hM.2.2 _ hv hc
  rw [Plan.price_eq, Plan.price_eq] at h
  unfold Plan.nPriv at h
  omega

/-- A plan that is not final has a nonempty cell. -/
theorem Plan.nonempty_of_not_final {P : Plan ι} {E : System ι} (h : ¬ P.Final E) :
    ∃ X, InCell E X := by
  by_contra hne
  apply h
  refine ⟨⟨fun _ => 0, 0⟩, false, fun X hX => absurd ⟨X, hX⟩ hne⟩

end DenseMcsp
