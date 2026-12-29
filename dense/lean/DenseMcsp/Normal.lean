/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Reduction

set_option linter.unusedSectionVars false

/-!
# Normalization from minimality

The paper's rules "substitute constants and simplify unary functions or repeated arguments"
are consequences of minimality of the pair (price, number of private gates): a rewrite that
lowers the pair contradicts `Minimal.improve`.

* `gate_class`, `priv_class`: every gate and every private gate is an XOR or an AND up to
  complements.
* `gate_args`: the two stored arguments of a gate are references to distinct nodes.
* `priv_arg`: the stored argument of a private gate is a reference.
* `no_dead`: every node with a positive price is read.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An XOR up to a complement of the output. -/
def XorOp (op : Research.B2.Gate) : Prop := ∃ c, ∀ p q, op p q = xor (xor p q) c

/-- An AND up to complements of the arguments and the output. -/
def AndOp (op : Research.B2.Gate) : Prop :=
  ∃ p₀ q₀ r, ∀ p q, op p q = xor (decide (p = p₀ ∧ q = q₀)) r

section minimal

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

theorem Minimal.gate_class (hM : Minimal E φ P) {k : ℕ} (hk : k < P.len)
    {op : Research.B2.Gate} {u w : Lit} (hn : P.node k = .gate op u w) :
    XorOp op ∨ AndOp op := by
  have hB : u.Below k ∧ w.Below k := by
    have := hM.1.1 k hk
    rwa [hn] at this
  have hcost : (P.node k).cost = 1 := by rw [hn]; rfl
  rcases op_class op with ⟨c, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | h | h
  · exfalso
    refine hM.improve hk (.lit (.const c)) (by simp [Instr.Below, Lit.Below]) ?_
      (Or.inl (by rw [hcost]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hn]
    simp only [Instr.eval, Lit.eval, h]
  · exfalso
    refine hM.improve hk (.lit (u.neg r)) (Lit.below_neg hB.1 r) ?_
      (Or.inl (by rw [hcost]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hn]
    simp only [Instr.eval, h, Lit.eval_neg]
  · exfalso
    refine hM.improve hk (.lit (w.neg r)) (Lit.below_neg hB.2 r) ?_
      (Or.inl (by rw [hcost]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hn]
    simp only [Instr.eval, h, Lit.eval_neg]
  · exact Or.inl h
  · exact Or.inr h

theorem Minimal.priv_class (hM : Minimal E φ P) {k : ℕ} (hk : k < P.len)
    {op : Research.B2.Gate} {u : Lit} {a : Form ι} (hn : P.node k = .priv op u a) :
    XorOp op ∨ AndOp op := by
  have hB : u.Below k := by
    have := hM.1.1 k hk
    rwa [hn] at this
  have hcost : (P.node k).cost = 6 := by rw [hn]; rfl
  rcases op_class op with ⟨c, h⟩ | ⟨r, h⟩ | ⟨r, h⟩ | h | h
  · exfalso
    refine hM.improve hk (.lit (.const c)) (by simp [Instr.Below, Lit.Below]) ?_
      (Or.inl (by rw [hcost]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hn]
    simp only [Instr.eval, Lit.eval, h]
  · exfalso
    refine hM.improve hk (.lit (u.neg r)) (Lit.below_neg hB r) ?_
      (Or.inl (by rw [hcost]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hn]
    simp only [Instr.eval, h, Lit.eval_neg]
  · exfalso
    refine hM.improve hk (.source (a.addConst r)) (by simp [Instr.Below]) ?_
      (Or.inr ⟨by rw [hcost]; simp [Instr.cost], by rw [hn]; simp [Instr.isPriv]⟩)
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hn]
    simp only [Instr.eval, h, Form.bit_addConst]
  · exact Or.inl h
  · exact Or.inr h

/-- The stored argument of a private gate is a reference. -/
theorem Minimal.priv_arg (hM : Minimal E φ P) {k : ℕ} (hk : k < P.len)
    {op : Research.B2.Gate} {u : Lit} {a : Form ι} (hn : P.node k = .priv op u a) :
    ∃ (j : ℕ) (s : Bool), u = .ref j s := by
  cases u with
  | ref j s => exact ⟨j, s, rfl⟩
  | const b =>
    exfalso
    have hcost : (P.node k).cost = 6 := by rw [hn]; rfl
    rcases gate_fix_left op b with ⟨c, h⟩ | ⟨c, h⟩
    · refine hM.improve hk (.lit (.const c)) (by simp [Instr.Below, Lit.Below]) ?_
        (Or.inl (by rw [hcost]; simp [Instr.cost]))
      refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
      intro X hX v _
      rw [hn]
      simp only [Instr.eval, Lit.eval, h]
    · refine hM.improve hk (.source (a.addConst c)) (by simp [Instr.Below]) ?_
        (Or.inr ⟨by rw [hcost]; simp [Instr.cost], by rw [hn]; simp [Instr.isPriv]⟩)
      refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
      intro X hX v _
      rw [hn]
      simp only [Instr.eval, Lit.eval, h, Form.bit_addConst]

/-- The two stored arguments of a gate are references to distinct nodes. -/
theorem Minimal.gate_args (hM : Minimal E φ P) {k : ℕ} (hk : k < P.len)
    {op : Research.B2.Gate} {u w : Lit} (hn : P.node k = .gate op u w) :
    ∃ (i j : ℕ) (s t : Bool), u = .ref i s ∧ w = .ref j t ∧ i ≠ j := by
  have hB : u.Below k ∧ w.Below k := by
    have := hM.1.1 k hk
    rwa [hn] at this
  have hcost : (P.node k).cost = 1 := by rw [hn]; rfl
  cases u with
  | const b =>
    exfalso
    rcases gate_fix_left op b with ⟨c, h⟩ | ⟨c, h⟩
    · refine hM.improve hk (.lit (.const c)) (by simp [Instr.Below, Lit.Below]) ?_
        (Or.inl (by rw [hcost]; simp [Instr.cost]))
      refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
      intro X hX v _
      rw [hn]
      simp only [Instr.eval, Lit.eval, h]
    · refine hM.improve hk (.lit (w.neg c)) (Lit.below_neg hB.2 c) ?_
        (Or.inl (by rw [hcost]; simp [Instr.cost]))
      refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
      intro X hX v _
      rw [hn]
      show op b (w.eval v) = (Lit.neg w c).eval v
      rw [Lit.eval_neg, h]
  | ref i s =>
    cases w with
    | const b =>
      exfalso
      rcases gate_fix_right op b with ⟨c, h⟩ | ⟨c, h⟩
      · refine hM.improve hk (.lit (.const c)) (by simp [Instr.Below, Lit.Below]) ?_
          (Or.inl (by rw [hcost]; simp [Instr.cost]))
        refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
        intro X hX v _
        rw [hn]
        simp only [Instr.eval, Lit.eval, h]
      · refine hM.improve hk (.lit ((Lit.ref i s).neg c)) (Lit.below_neg hB.1 c) ?_
          (Or.inl (by rw [hcost]; simp [Instr.cost]))
        refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
        intro X hX v _
        rw [hn]
        show op ((Lit.ref i s).eval v) b = (Lit.neg (Lit.ref i s) c).eval v
        rw [Lit.eval_neg, h]
    | ref j t =>
      by_cases hij : i = j
      · exfalso
        subst hij
        -- a function of one node
        let f : Bool → Bool := fun z => op (xor z s) (xor z t)
        by_cases hf : f false = f true
        · refine hM.improve hk (.lit (.const (f false))) (by simp [Instr.Below, Lit.Below]) ?_
            (Or.inl (by rw [hcost]; simp [Instr.cost]))
          refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
          intro X hX v _
          rw [hn]
          simp only [Instr.eval, Lit.eval]
          cases hv : v i
          · simp [f]
          · simpa [f] using hf.symm
        · refine hM.improve hk (.lit (.ref i (f false))) hB.1 ?_
            (Or.inl (by rw [hcost]; simp [Instr.cost]))
          refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
          intro X hX v _
          rw [hn]
          simp only [Instr.eval, Lit.eval]
          cases hv : v i
          · simp [f]
          · have : f true = !f false := by
              cases h1 : f false <;> cases h2 : f true <;> simp_all
            simpa [f] using this
      · exact ⟨i, j, s, t, rfl, rfl, hij⟩

/-- Every node with a positive price is read by another node or by the output. -/
theorem Minimal.no_dead (hM : Minimal E φ P) {k : ℕ} (hk : k < P.len)
    (hc : 0 < (P.node k).cost) :
    (∃ m < P.len, m ≠ k ∧ (P.node m).Uses k) ∨ P.out.IsRef k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hun, hout⟩ := hcon
  obtain ⟨hv, hcm, hp⟩ := dead_plan hM.1 hM.2.1 hk
    (fun m hm hmk => hun m hm hmk) hout
  have h := hM.2.2 _ hv hcm
  omega

end minimal

end DenseMcsp
