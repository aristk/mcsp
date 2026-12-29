/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Ops

set_option linter.unusedSectionVars false

/-!
# The case "a source with a private reader" (§3.3)

Let a minimal plan store a source `x` with form `a` and a private gate `k` reading `x`.
Minimality forces the gate `k` to be an AND up to complements: a constant, a unary function
or an XOR could be replaced by a cheaper node or by a source. Asking `a` then removes the
source (price 6) on both answers. On the blocking answer the private gate becomes constant
(price 6 more), and on the passing answer it becomes a source (no change). This is the step
with credits `12` and `6`.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Forms -/

/-- The form shifted by a constant. -/
def Form.addConst (a : Form ι) (c : Bool) : Form ι := ⟨a.coeff, a.const + val c⟩

/-- The sum of two forms. -/
def Form.add (a b : Form ι) : Form ι := ⟨fun i => a.coeff i + b.coeff i, a.const + b.const⟩

theorem zmod2_decide_add (u w : ZMod 2) :
    decide (u + w = 1) = xor (decide (u = 1)) (decide (w = 1)) := by
  revert u w
  decide

theorem decide_val (c : Bool) : decide (val c = 1) = c := by
  cases c <;> decide

theorem Form.bit_addConst (a : Form ι) (c : Bool) (X : ι → Bool) :
    (a.addConst c).bit X = xor (a.bit X) c := by
  have h : (a.addConst c).value X = a.value X + val c := by
    unfold Form.value Form.addConst
    ring
  unfold Form.bit
  rw [h, zmod2_decide_add, decide_val]

theorem Form.bit_add (a b : Form ι) (X : ι → Bool) :
    (a.add b).bit X = xor (a.bit X) (b.bit X) := by
  have h : (a.add b).value X = a.value X + b.value X := by
    unfold Form.value Form.add
    simp only [add_mul, sum_add_distrib]
    ring
  unfold Form.bit
  rw [h, zmod2_decide_add]

/-- A form that does not vary on a cell has the same bit at all its points. -/
theorem const_of_not_varies {E : System ι} {a : Form ι} (h : ¬ Varies E a) {X Y : ι → Bool}
    (hX : InCell E X) (hY : InCell E Y) : a.bit X = a.bit Y := by
  by_contra hne
  apply h
  cases h1 : a.bit X <;> cases h2 : a.bit Y
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨X, Y, hX, hY, h1, h2⟩
  · exact ⟨Y, X, hY, hX, h2, h1⟩
  · exact absurd (h1.trans h2.symm) hne

/-! ### Gates -/

set_option maxRecDepth 100000 in
/-- Every binary function is constant, depends on one argument, is an XOR, or is an AND
    up to complements of the arguments and of the output. -/
theorem op_class (op : Research.B2.Gate) :
    (∃ c, ∀ p q, op p q = c) ∨ (∃ r, ∀ p q, op p q = xor p r) ∨
    (∃ r, ∀ p q, op p q = xor q r) ∨ (∃ c, ∀ p q, op p q = xor (xor p q) c) ∨
    (∃ p₀ q₀ r, ∀ p q, op p q = xor (decide (p = p₀ ∧ q = q₀)) r) := by
  revert op
  decide

/-! ### Fixing a source -/

/-- Fix the source at node `x` to the constant `b`. -/
def Plan.fixSource (P : Plan ι) (x : ℕ) (b : Bool) : Plan ι := P.set x (.lit (.const b))

theorem fixSource_computes {P : Plan ι} {E : System ι} {f : (ι → Bool) → Bool}
    (hc : P.Computes E f) {x : ℕ} (hx : x < P.len) {a : Form ι} (hxn : P.node x = .source a)
    (b : Bool) : (P.fixSource x b).Computes ((a, b) :: E) f := by
  refine Plan.set_computes hc (fun X hX => ((inCell_cons _ _ _ _).1 hX).2) hx _ ?_
  intro X hX v _
  rw [hxn]
  exact ((inCell_cons _ _ _ _).1 hX).1

/-- After fixing the source at `x`, replace the node `k`. -/
theorem fix_set_computes {P : Plan ι} {E : System ι} {f : (ι → Bool) → Bool}
    (hc : P.Computes E f) {x k : ℕ} (hx : x < P.len) (hk : k < P.len) (hxk : k ≠ x)
    {a : Form ι} (hxn : P.node x = .source a) (b : Bool) (I : Instr ι)
    (hI : ∀ X, InCell ((a, b) :: E) X → ∀ v : ℕ → Bool, v x = b →
      (P.node k).eval X v = I.eval X v) :
    ((P.fixSource x b).set k I).Computes ((a, b) :: E) f := by
  refine Plan.set_computes (fixSource_computes hc hx hxn b) (fun _ h => h) hk I ?_
  intro X hX v hv
  have hvx : v x = b := by
    have := hv x hx
    rw [Plan.set_node_ne _ (Ne.symm hxk)] at this
    rw [this]
    simp [Plan.fixSource, Instr.eval, Lit.eval]
  have hkn : (P.fixSource x b).node k = P.node k := by
    simp only [Plan.fixSource]
    exact Plan.set_node_ne _ hxk _
  rw [hkn]
  exact hI X hX v hvx

theorem fix_set_valid {P : Plan ι} (hP : P.Valid) {x k : ℕ} (hx : x < P.len) (hk : k < P.len)
    (b : Bool) {I : Instr ι} (hI : I.Below k) : ((P.fixSource x b).set k I).Valid :=
  Plan.set_valid (Plan.set_valid hP hx (by simp [Instr.Below, Lit.Below])) hk hI

theorem fix_set_price (P : Plan ι) {x k : ℕ} (hx : x < P.len) (hk : k < P.len) (hxk : k ≠ x)
    (b : Bool) (I : Instr ι) :
    ((P.fixSource x b).set k I).price + (P.node x).cost + (P.node k).cost =
      P.price + I.cost := by
  have h1 : (P.fixSource x b).tot Instr.cost + (P.node x).cost = P.tot Instr.cost + 0 :=
    Plan.tot_set Instr.cost P hx (.lit (.const b))
  have h2 := Plan.tot_set Instr.cost (P.fixSource x b) (j := k) hk I
  have hkn : (P.fixSource x b).node k = P.node k := Plan.set_node_ne _ hxk _
  rw [hkn] at h2
  rw [Plan.price_eq, Plan.price_eq]
  omega

/-! ### Two answers: block and pass -/

/-- A question with a blocking answer paying `12` and a passing answer paying `6`. -/
theorem frag_block_pass {f : (ι → Bool) → Bool} {P : Plan ι} {E : System ι} {a : Form ι}
    (hvar : Varies E a) (bb : Bool) (Qb Qp : Plan ι) (hQb : Qb.Valid) (hQp : Qp.Valid)
    (cb : Qb.Computes ((a, bb) :: E) f) (cp : Qp.Computes ((a, !bb) :: E) f)
    (pb : (Qb.price : ℤ) + 12 ≤ P.price) (pp : (Qp.price : ℤ) + 6 ≤ P.price) :
    Frag f P E 0 := by
  cases bb
  · exact Frag.ask a (-3) (by norm_num) hvar
      (Frag.stop (by norm_num) Qb hQb cb (by push_cast; linarith))
      (Frag.stop (by norm_num) Qp hQp cp (by push_cast; linarith))
  · exact Frag.ask a 3 (by norm_num) hvar
      (Frag.stop (by norm_num) Qp hQp cp (by push_cast; linarith))
      (Frag.stop (by norm_num) Qb hQb cb (by push_cast; linarith))

/-! ### The case -/

theorem case_source_priv {f : (ι → Bool) → Bool} {E : System ι} {P : Plan ι}
    (hM : Minimal E f P) (hne : ∃ X, InCell E X)
    {x k : ℕ} {a : Form ι} {op : Research.B2.Gate} {s : Bool} {a' : Form ι}
    (hxn : P.node x = .source a) (hkn : P.node k = .priv op (.ref x s) a')
    (hk : k < P.len) : Frag f P E 0 := by
  have hxk : x < k := by
    have := hM.1.1 k hk
    rw [hkn] at this
    exact this
  have hx : x < P.len := lt_trans hxk hk
  have hkx : k ≠ x := by omega
  have hxk' : x ≠ k := by omega
  have hcx : (P.node x).cost = 6 := by rw [hxn]; rfl
  have hck : (P.node k).cost = 6 := by rw [hkn]; rfl
  have hpk : (P.node k).isPriv = 1 := by rw [hkn]; rfl
  -- the value of `x` in any valuation of a plan that agrees with `P` at `x`
  have hvx : ∀ (I : Instr ι) X v, (P.set k I).Holds X v → v x = a.bit X := by
    intro I X v hv
    have := hv x hx
    rw [Plan.set_node_ne _ hxk', hxn] at this
    exact this
  have hev : ∀ X (v : ℕ → Bool), (P.node k).eval X v = op (xor (v x) s) (a'.bit X) := by
    intro X v
    rw [hkn]
    rfl
  -- the source varies on the cell
  have hvar : Varies E a := by
    by_contra hnv
    obtain ⟨X0, hX0⟩ := hne
    refine hM.improve hx (.lit (.const (a.bit X0))) (by simp [Instr.Below, Lit.Below]) ?_
      (Or.inl (by rw [hcx]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hx _ ?_
    intro X hX v _
    rw [hxn]
    exact const_of_not_varies hnv hX hX0
  rcases op_class op with ⟨c, hc⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨c, hc⟩ | ⟨p₀, q₀, r, hr⟩
  · -- constant gate
    exfalso
    refine hM.improve hk (.lit (.const c)) (by simp [Instr.Below, Lit.Below]) ?_
      (Or.inl (by rw [hck]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hev, hc]
    rfl
  · -- depends on the source only
    exfalso
    refine hM.improve hk (.lit (.ref x (xor s r))) hxk ?_
      (Or.inl (by rw [hck]; simp [Instr.cost]))
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hev, hr]
    simp [Instr.eval, Lit.eval]
  · -- depends on the private form only
    exfalso
    refine hM.improve hk (.source (a'.addConst r)) (by simp [Instr.Below]) ?_
      (Or.inr ⟨by rw [hck]; simp [Instr.cost], by rw [hpk]; simp [Instr.isPriv]⟩)
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v _
    rw [hev, hr]
    simp [Instr.eval, Form.bit_addConst]
  · -- an XOR of the source and the private form
    exfalso
    refine hM.improve hk (.source ((a.add a').addConst (xor s c))) (by simp [Instr.Below]) ?_
      (Or.inr ⟨by rw [hck]; simp [Instr.cost], by rw [hpk]; simp [Instr.isPriv]⟩)
    refine Plan.set_computes hM.2.1 (fun _ h => h) hk _ ?_
    intro X hX v hv
    rw [hev, hc, hvx _ X v hv]
    simp only [Instr.eval, Form.bit_addConst, Form.bit_add]
    cases a.bit X <;> cases a'.bit X <;> cases s <;> cases c <;> rfl
  · -- an AND: ask the source
    let bb : Bool := xor (!p₀) s
    have hQbv : ((P.fixSource x bb).set k (.lit (.const r))).Valid :=
      fix_set_valid hM.1 hx hk bb (by simp [Instr.Below, Lit.Below])
    have hQpv : ((P.fixSource x (!bb)).set k (.source (a'.addConst (xor (!q₀) r)))).Valid :=
      fix_set_valid hM.1 hx hk (!bb) (by simp [Instr.Below])
    refine frag_block_pass hvar bb _ _ hQbv hQpv ?_ ?_ ?_ ?_
    · refine fix_set_computes hM.2.1 hx hk hkx hxn bb _ ?_
      intro X hX v hv
      rw [hev, hr, hv]
      generalize a'.bit X = y
      cases p₀ <;> cases s <;> cases q₀ <;> cases r <;> cases y <;> rfl
    · refine fix_set_computes hM.2.1 hx hk hkx hxn (!bb) _ ?_
      intro X hX v hv
      rw [hev, hr, hv]
      simp only [Instr.eval, Form.bit_addConst]
      generalize a'.bit X = y
      cases p₀ <;> cases s <;> cases q₀ <;> cases r <;> cases y <;> rfl
    · have := fix_set_price P hx hk hkx bb (.lit (.const r))
      have h0 : (Instr.lit (Lit.const r) : Instr ι).cost = 0 := rfl
      rw [hcx, hck, h0] at this
      omega
    · have := fix_set_price P hx hk hkx (!bb) (.source (a'.addConst (xor (!q₀) r)))
      have h0 : (Instr.source (a'.addConst (xor (!q₀) r)) : Instr ι).cost = 6 := rfl
      rw [hcx, hck, h0] at this
      omega

end DenseMcsp
