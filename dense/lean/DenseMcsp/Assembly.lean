/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Plan
import DenseMcsp.Tail
import DenseMcsp.Statements

/-!
# Assembly of Theorem 2 from a step lemma

The combinatorial core of §3 is packaged as `StepLemma f`: from every plan `P` valid on a
cell `E` whose output is not affine there, one can ask affine questions (a fragment `Frag`)
such that at every leaf a plan `P'` valid on the smaller cell remains, and the price of `P'`
plus the credits of the questions asked is at most the price of `P`. A question `a` with
number `d ∈ [-3, 3]` gives credit `9 - d` to answer `0` and `9 + d` to answer `1`.

This file proves, without any case analysis, that a step lemma yields `ExactTree`: the tree
is built by strong induction on the price, `frag_tree` places the subtrees at the leaves of a
fragment, and `final_tree` finishes a plan whose output is affine with at most one question.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A question `a` takes both values on the cell of `E`. -/
def Varies (E : System ι) (a : Form ι) : Prop :=
  ∃ X Y, InCell E X ∧ InCell E Y ∧ a.bit X = false ∧ a.bit Y = true

/-- On the cell of `E` the output of `P` is an affine form, possibly constant. -/
def Plan.Final (P : Plan ι) (E : System ι) : Prop :=
  ∃ (a : Form ι) (c : Bool), ∀ X, InCell E X → ∀ v, P.Holds X v →
    P.out.eval v = xor (a.bit X) c

/-- A fragment of questions below the cell `E` after credits `c` were paid. Each leaf `stop`
    carries a plan on its cell, paid for by the credits. -/
inductive Frag (f : (ι → Bool) → Bool) (P : Plan ι) : System ι → ℤ → Prop
  | stop {E : System ι} {c : ℤ} (hc : 0 < c) (P' : Plan ι) (hv : P'.Valid)
      (hcomp : P'.Computes E f) (hp : (P'.price : ℤ) + c ≤ P.price) : Frag f P E c
  | ask {E : System ι} {c : ℤ} (a : Form ι) (d : ℤ) (hd : |d| ≤ 3) (hvar : Varies E a)
      (h0 : Frag f P ((a, false) :: E) (c + (9 - d)))
      (h1 : Frag f P ((a, true) :: E) (c + (9 + d))) : Frag f P E c

/-- The combinatorial core of §3: every plan with a non-affine output admits a fragment. -/
def StepLemma (f : (ι → Bool) → Bool) : Prop :=
  ∀ (E : System ι) (P : Plan ι), P.Valid → P.Computes E f → ¬ P.Final E → Frag f P E 0

omit [DecidableEq ι] in
theorem Frag.bound {f : (ι → Bool) → Bool} {P : Plan ι} {E : System ι} {c : ℤ}
    (h : Frag f P E c) : c ≤ P.price := by
  induction h with
  | stop hc P' hv hcomp hp =>
    have : (0 : ℤ) ≤ P'.price := Nat.cast_nonneg _
    linarith
  | ask a d hd hvar h0 h1 ih0 ih1 =>
    have := (abs_le.1 hd).2
    linarith

/-- A plan with an affine output is finished by at most one question. -/
theorem final_tree {f : (ι → Bool) → Bool} {E : System ι} {P : Plan ι} {B s : ℝ}
    (hv : P.Valid) (hc : P.Computes E f) (hF : P.Final E) (hs : s ≤ B) :
    ∃ t : CTree ι, t.Bounded ∧ t.Budget B s ∧ Tree.Fair E t.forget ∧
      ∀ X, InCell E X → t.forget.eval X = f X := by
  obtain ⟨a, c, hout⟩ := hF
  have hf : ∀ X, InCell E X → f X = xor (a.bit X) c := by
    intro X hX
    obtain ⟨v, hv'⟩ := Plan.exists_holds hv X
    rw [← hc X hX v hv']
    exact hout X hX v hv'
  by_cases hvar : Varies E a
  · refine ⟨.query a 0 (.leaf (xor false c)) (.leaf (xor true c)), ?_, ?_, ?_, ?_⟩
    · exact ⟨by simp, trivial, trivial⟩
    · exact ⟨hs, trivial, trivial⟩
    · exact ⟨hvar, trivial, trivial⟩
    · intro X hX
      simp only [CTree.forget, Tree.eval, hf X hX]
      cases a.bit X <;> rfl
  · by_cases hne : ∃ X0, InCell E X0
    · obtain ⟨X0, hX0⟩ := hne
      refine ⟨.leaf (xor (a.bit X0) c), trivial, trivial, trivial, ?_⟩
      intro X hX
      have hconst : a.bit X = a.bit X0 := by
        by_contra hne'
        apply hvar
        cases h1 : a.bit X <;> cases h2 : a.bit X0
        · exact absurd (h1.trans h2.symm) hne'
        · exact ⟨X, X0, hX, hX0, h1, h2⟩
        · exact ⟨X0, X, hX0, hX, h2, h1⟩
        · exact absurd (h1.trans h2.symm) hne'
      simp only [CTree.forget, Tree.eval, hf X hX, hconst]
    · refine ⟨.leaf false, trivial, trivial, trivial, ?_⟩
      intro X hX
      exact absurd ⟨X, hX⟩ hne

omit [DecidableEq ι] in
/-- Placing subtrees at the leaves of a fragment. -/
theorem frag_tree {f : (ι → Bool) → Bool} {B : ℝ} {P : Plan ι} {s0 : ℝ}
    (hs : s0 + P.price ≤ B)
    (IH : ∀ (E' : System ι) (P' : Plan ι) (s' : ℝ), P'.price < P.price → P'.Valid →
      P'.Computes E' f → s' + P'.price ≤ B →
      ∃ t : CTree ι, t.Bounded ∧ t.Budget B s' ∧ Tree.Fair E' t.forget ∧
        ∀ X, InCell E' X → t.forget.eval X = f X)
    {E : System ι} {c : ℤ} (F : Frag f P E c) :
    ∃ t : CTree ι, t.Bounded ∧ t.Budget B (s0 + c) ∧ Tree.Fair E t.forget ∧
      ∀ X, InCell E X → t.forget.eval X = f X := by
  induction F with
  | stop hc P' hv hcomp hp =>
    rename_i E c
    apply IH E P' (s0 + c) _ hv hcomp
    · have : ((P'.price : ℤ) + c : ℝ) ≤ P.price := by exact_mod_cast hp
      push_cast at this
      linarith
    · have : (P'.price : ℤ) < P.price := by omega
      exact_mod_cast this
  | ask a d hd hvar h0 h1 ih0 ih1 =>
    rename_i E c
    obtain ⟨t0, hb0, hbu0, hf0, he0⟩ := ih0
    obtain ⟨t1, hb1, hbu1, hf1, he1⟩ := ih1
    have hcle : (c : ℝ) ≤ P.price := by
      have := (Frag.ask a d hd hvar h0 h1).bound
      exact_mod_cast this
    have e0 : s0 + ((c + (9 - d) : ℤ) : ℝ) = s0 + c + (9 - (d : ℝ)) := by push_cast; ring
    have e1 : s0 + ((c + (9 + d) : ℤ) : ℝ) = s0 + c + (9 + (d : ℝ)) := by push_cast; ring
    rw [e0] at hbu0
    rw [e1] at hbu1
    refine ⟨.query a d t0 t1, ⟨?_, hb0, hb1⟩, ⟨?_, hbu0, hbu1⟩, ⟨hvar, hf0, hf1⟩, ?_⟩
    · have : |(d : ℝ)| ≤ 3 := by exact_mod_cast hd
      exact this
    · linarith
    · intro X hX
      simp only [CTree.forget, Tree.eval]
      cases hbit : a.bit X
      · simp only [Bool.false_eq_true, ite_false]
        exact he0 X ((inCell_cons _ _ _ _).2 ⟨hbit, hX⟩)
      · simp only [ite_true]
        exact he1 X ((inCell_cons _ _ _ _).2 ⟨hbit, hX⟩)

/-- A step lemma gives a credited tree for every plan whose price fits the budget. -/
theorem tree_of_plan {f : (ι → Bool) → Bool} (hstep : StepLemma f) (B : ℝ) :
    ∀ (n : ℕ) (E : System ι) (P : Plan ι) (s : ℝ), P.price = n → P.Valid → P.Computes E f →
      s + P.price ≤ B →
      ∃ t : CTree ι, t.Bounded ∧ t.Budget B s ∧ Tree.Fair E t.forget ∧
        ∀ X, InCell E X → t.forget.eval X = f X := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E P s hn hv hc hb
    by_cases hF : P.Final E
    · exact final_tree hv hc hF (by have : (0 : ℝ) ≤ P.price := Nat.cast_nonneg _; linarith)
    · have F := hstep E P hv hc hF
      have := frag_tree (s0 := s) hb (fun E' P' s' hlt hv' hc' hb' =>
        ih P'.price (by omega) E' P' s' rfl hv' hc' hb') F
      simpa using this

/-- Theorem 2 follows from the step lemma for all circuits. -/
theorem exactTree_of_step
    (hstep : ∀ (N : ℕ) (T : Research.B2.Circuit N), StepLemma (ι := Fin N) T.eval) :
    ExactTree := by
  intro N hN T
  have hP := Plan.initial T
  obtain ⟨t, hbd, hbud, hfair, heval⟩ := tree_of_plan (hstep N T) ((6 * N + T.cost : ℕ) : ℝ)
    (Plan.initial T).price [] (Plan.initial T) 0 rfl (initial_valid T) (initial_computes T)
    (by
      have := initial_price T
      have : ((Plan.initial T).price : ℝ) ≤ ((6 * N + T.cost : ℕ) : ℝ) := by exact_mod_cast this
      linarith)
  refine ⟨t.forget, hfair, fun X => heval X (inCell_nil X), fun h hh => ?_⟩
  have := tail_bound t ((6 * N + T.cost : ℕ) : ℝ) hbd hbud hfair h hh
  have e : 9 * (h : ℝ) - ((6 * N + T.cost : ℕ) : ℝ) = 9 * h - 6 * N - T.cost := by
    push_cast; ring
  rw [e] at this
  exact this

end DenseMcsp
