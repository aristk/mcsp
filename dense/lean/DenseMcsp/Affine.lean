/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Normal

set_option linter.unusedSectionVars false

/-!
# Plans made of sources and XOR gates are affine

If every node of a plan is a source, a copy or an XOR gate, then every node, and the output, is
an affine form of the input. Hence a minimal plan with a non-affine output on a cell contains a
private gate or an AND gate: the start of the scan for the chosen gate.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On every valuation of `P` the node `k` is an affine form of the input. -/
def Plan.AffNode (P : Plan ι) (k : ℕ) : Prop :=
  ∃ (a : Form ι) (c : Bool), ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v →
    v k = xor (a.bit X) c

theorem bool_aux8 (x y c1 c2 c0 : Bool) :
    xor (xor (xor x c1) (xor y c2)) c0 = xor (xor x y) (xor (xor c1 c2) c0) := by
  cases x <;> cases y <;> cases c1 <;> cases c2 <;> cases c0 <;> rfl

theorem aff_lit {P : Plan ι} {n : ℕ} (h : ∀ i < n, P.AffNode i) (l : Lit) (hl : l.Below n) :
    ∃ (a : Form ι) (c : Bool), ∀ (X : ι → Bool) (v : ℕ → Bool), P.Holds X v →
      l.eval v = xor (a.bit X) c := by
  cases l with
  | const b =>
    exact ⟨Form.constF false, b, fun X v _ => by simp [Lit.eval, Form.constF_bit]⟩
  | ref j s =>
    obtain ⟨a, c, hj⟩ := h j hl
    exact ⟨a, xor c s, fun X v hv => by
      simp only [Lit.eval]
      rw [hj X v hv, Bool.xor_assoc]⟩

theorem aff_all {P : Plan ι} (hP : P.Valid)
    (hnodes : ∀ k < P.len, (∃ a, P.node k = .source a) ∨ (∃ l, P.node k = .lit l) ∨
      (∃ op u w, P.node k = .gate op u w ∧ XorOp op)) :
    ∀ k < P.len, P.AffNode k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hB := hP.1 k hk
    have ih' : ∀ i < k, P.AffNode i := fun i hi => ih i hi (by omega)
    rcases hnodes k hk with ⟨a, ha⟩ | ⟨l, hl⟩ | ⟨op, u, w, hn, hx⟩
    · exact ⟨a, false, fun X v hv => by rw [hv k hk, ha]; simp [Instr.eval]⟩
    · rw [hl] at hB
      obtain ⟨a, c, h⟩ := aff_lit ih' l hB
      exact ⟨a, c, fun X v hv => by rw [hv k hk, hl]; exact h X v hv⟩
    · rw [hn] at hB
      obtain ⟨a1, c1, h1⟩ := aff_lit ih' u hB.1
      obtain ⟨a2, c2, h2⟩ := aff_lit ih' w hB.2
      obtain ⟨c0, hc0⟩ := hx
      refine ⟨a1.add a2, xor (xor c1 c2) c0, fun X v hv => ?_⟩
      rw [hv k hk, hn]
      simp only [Instr.eval, hc0, h1 X v hv, h2 X v hv, Form.bit_add]
      exact bool_aux8 _ _ _ _ _

theorem final_of_xor_nodes {E : System ι} {P : Plan ι} (hP : P.Valid)
    (hnodes : ∀ k < P.len, (∃ a, P.node k = .source a) ∨ (∃ l, P.node k = .lit l) ∨
      (∃ op u w, P.node k = .gate op u w ∧ XorOp op)) : P.Final E := by
  obtain ⟨a, c, h⟩ := aff_lit (aff_all hP hnodes) P.out hP.2
  exact ⟨a, c, fun X _ v hv => h X v hv⟩

/-- A minimal plan whose output is not affine on the cell has a private gate or an AND gate. -/
theorem Minimal.exists_and_priv {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}
    (hM : Minimal E φ P) (hnf : ¬ P.Final E) :
    ∃ k < P.len, (∃ op u a, P.node k = .priv op u a) ∨
      (∃ op u w, P.node k = .gate op u w ∧ AndOp op) := by
  by_contra hcon
  push Not at hcon
  refine hnf (final_of_xor_nodes hM.1 fun k hk => ?_)
  cases hn : P.node k with
  | source a => exact Or.inl ⟨a, rfl⟩
  | lit l => exact Or.inr (Or.inl ⟨l, rfl⟩)
  | priv op u a => exact absurd hn ((hcon k hk).1 op u a)
  | gate op u w =>
    rcases hM.gate_class hk hn with hx | ha
    · exact Or.inr (Or.inr ⟨op, u, w, rfl, hx⟩)
    · exact absurd ha (fun h => (hcon k hk).2 op u w hn h)

end DenseMcsp
