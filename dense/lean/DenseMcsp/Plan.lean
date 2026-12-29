/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Model

/-!
# Plans (§3 of `dense-mcsp.tex`)

A *plan* computes a circuit on a cell by a list of instructions. Node `j` is one of

* `source a`: any affine form `a`, price 6;
* `gate op u w`: any binary function of two literals, price 1;
* `priv op u a`: any binary function of a literal and an affine form, price 6;
* `lit u`: a copy of a literal, price 0 (a deleted or replaced signal).

A literal is a constant or a stored node with a free complement. Nodes are numbered and
refer only to smaller numbers. Deleting a signal means turning its node into a `lit`, so
no renumbering is ever needed. `Plan.Computes P E f` says that on the cell of `E` the
output of `P` equals `f`, for every valuation of the nodes obeying the instructions.

`Plan.initial T` is the plan "store the inputs and run the circuit"; its price is at most
`6N + g`.
-/

namespace DenseMcsp

open Finset

/-- A constant or a stored node with a free complement. -/
inductive Lit where
  | const : Bool → Lit
  | ref : ℕ → Bool → Lit

namespace Lit

def eval (v : ℕ → Bool) : Lit → Bool
  | const b => b
  | ref j n => xor (v j) n

/-- The literal refers only to nodes below `k`. -/
def Below (k : ℕ) : Lit → Prop
  | const _ => True
  | ref j _ => j < k

theorem Below.mono {k m : ℕ} {l : Lit} (h : l.Below k) (hkm : k ≤ m) : l.Below m := by
  cases l with
  | const b => trivial
  | ref j n => exact lt_of_lt_of_le h hkm

theorem eval_congr {v w : ℕ → Bool} {k : ℕ} {l : Lit} (hl : l.Below k)
    (h : ∀ i < k, v i = w i) : l.eval v = l.eval w := by
  cases l with
  | const b => rfl
  | ref j n => simp only [eval]; rw [h j hl]

end Lit

/-- One node of a plan. -/
inductive Instr (ι : Type*) where
  | source : Form ι → Instr ι
  | gate : Research.B2.Gate → Lit → Lit → Instr ι
  | priv : Research.B2.Gate → Lit → Form ι → Instr ι
  | lit : Lit → Instr ι

namespace Instr

variable {ι : Type*} [Fintype ι]

def cost : Instr ι → ℕ
  | source _ => 6
  | gate _ _ _ => 1
  | priv _ _ _ => 6
  | lit _ => 0

def eval (X : ι → Bool) (v : ℕ → Bool) : Instr ι → Bool
  | source a => a.bit X
  | gate op u w => op (u.eval v) (w.eval v)
  | priv op u a => op (u.eval v) (a.bit X)
  | lit u => u.eval v

/-- The instruction refers only to nodes below `k`. -/
def Below (k : ℕ) : Instr ι → Prop
  | source _ => True
  | gate _ u w => u.Below k ∧ w.Below k
  | priv _ u _ => u.Below k
  | lit u => u.Below k

theorem eval_congr {X : ι → Bool} {v w : ℕ → Bool} {k : ℕ} {I : Instr ι} (hI : I.Below k)
    (h : ∀ i < k, v i = w i) : I.eval X v = I.eval X w := by
  cases I with
  | source a => rfl
  | gate op u t =>
    simp only [eval]
    rw [Lit.eval_congr hI.1 h, Lit.eval_congr hI.2 h]
  | priv op u a =>
    simp only [eval]
    rw [Lit.eval_congr hI h]
  | lit u =>
    simp only [eval]
    exact Lit.eval_congr hI h

end Instr

/-- A plan: `len` numbered nodes and an output literal. -/
structure Plan (ι : Type*) where
  len : ℕ
  node : ℕ → Instr ι
  out : Lit

namespace Plan

variable {ι : Type*} [Fintype ι]

/-- The total price of the nodes. -/
def price (P : Plan ι) : ℕ := ∑ j ∈ range P.len, (P.node j).cost

/-- Nodes refer only to smaller numbers, and the output to existing nodes. -/
def Valid (P : Plan ι) : Prop := (∀ j < P.len, (P.node j).Below j) ∧ P.out.Below P.len

/-- `v` assigns to every node the value its instruction gives at the input `X`. -/
def Holds (P : Plan ι) (X : ι → Bool) (v : ℕ → Bool) : Prop :=
  ∀ j < P.len, v j = (P.node j).eval X v

/-- On the cell of `E` the output of `P` equals `f`. -/
def Computes (P : Plan ι) (E : System ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ X, InCell E X → ∀ v, P.Holds X v → P.out.eval v = f X

theorem holds_unique {P : Plan ι} (hP : P.Valid) {X : ι → Bool} {v w : ℕ → Bool}
    (hv : P.Holds X v) (hw : P.Holds X w) : ∀ j < P.len, v j = w j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rw [hv j hj, hw j hj]
    exact Instr.eval_congr (hP.1 j hj) fun i hi => ih i hi (by omega)

/-- Every valid plan has a valuation at every input. -/
theorem exists_holds {P : Plan ι} (hP : P.Valid) (X : ι → Bool) : ∃ v, P.Holds X v := by
  have key : ∀ n, n ≤ P.len → ∃ v : ℕ → Bool, ∀ j < n, v j = (P.node j).eval X v := by
    intro n
    induction n with
    | zero => intro _; exact ⟨fun _ => false, fun j hj => absurd hj (by omega)⟩
    | succ n ih =>
      intro hn
      obtain ⟨v, hv⟩ := ih (by omega)
      refine ⟨Function.update v n ((P.node n).eval X v), fun j hj => ?_⟩
      have hcongr : ∀ m ≤ n, ∀ i < m, Function.update v n ((P.node n).eval X v) i = v i :=
        fun m hm i hi => Function.update_of_ne (by omega) _ _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
      · rw [Function.update_of_ne (by omega), hv j hlt]
        exact Instr.eval_congr (hP.1 j (by omega)) fun i hi => (hcongr j (by omega) i hi).symm
      · subst heq
        rw [Function.update_self]
        exact Instr.eval_congr (hP.1 j (by omega)) fun i hi => (hcongr j le_rfl i hi).symm
  obtain ⟨v, hv⟩ := key P.len le_rfl
  exact ⟨v, hv⟩

/-- A plan that computes `f` on a cell computes it on every smaller cell. -/
theorem Computes.mono {P : Plan ι} {E E' : System ι} {f : (ι → Bool) → Bool}
    (h : P.Computes E f) (sub : ∀ X, InCell E' X → InCell E X) : P.Computes E' f :=
  fun X hX v hv => h X (sub X hX) v hv

end Plan

/-! ### The initial plan -/

open Research.B2 in
/-- The literal of a wire in an environment. -/
def wireLit {n : ℕ} (env : Fin n → Lit) : Wire n → Lit
  | .input i => env i
  | .const b => .const b

theorem wireLit_eval {n : ℕ} (env : Fin n → Lit) (v : ℕ → Bool) (w : Research.B2.Wire n) :
    (wireLit env w).eval v = w.eval (fun i => (env i).eval v) := by
  cases w <;> rfl

/-- The nodes `k, k+1, …` for the gates of a circuit. -/
def compileNodes {ι : Type*} : {n : ℕ} → Research.B2.Circuit n → (Fin n → Lit) → ℕ →
    ℕ → Instr ι
  | _, .output _, _, _ => fun _ => .lit (.const false)
  | _, .gate g a b tail, env, k =>
      fun j => if j = k then .gate g (wireLit env a) (wireLit env b)
        else compileNodes tail (Fin.cases (Lit.ref k false) env) (k + 1) j

/-- The literal of the output of a circuit whose gates start at node `k`. -/
def compileOut : {n : ℕ} → Research.B2.Circuit n → (Fin n → Lit) → ℕ → Lit
  | _, .output w, env, _ => wireLit env w
  | _, .gate _ _ _ tail, env, k => compileOut tail (Fin.cases (Lit.ref k false) env) (k + 1)

section compile

variable {ι : Type*} [Fintype ι]

theorem compile_eval (X : ι → Bool) (v : ℕ → Bool) : ∀ {n : ℕ} (c : Research.B2.Circuit n)
    (env : Fin n → Lit) (k : ℕ),
    (∀ j, k ≤ j → j < k + c.cost → v j = (compileNodes (ι := ι) c env k j).eval X v) →
    (compileOut c env k).eval v = c.eval (fun i => (env i).eval v) := by
  intro n c
  induction c with
  | output w =>
    intro env k _
    exact wireLit_eval env v w
  | @gate n g a b tail ih =>
    intro env k hH
    have hk := hH k le_rfl (by simp [Research.B2.Circuit.cost])
    have hk' : v k = g ((wireLit env a).eval v) ((wireLit env b).eval v) := by
      rw [hk]
      simp [compileNodes, Instr.eval]
    have h := ih (Fin.cases (Lit.ref k false) env) (k + 1) (by
      intro j hj hj'
      have := hH j (by omega) (by simp [Research.B2.Circuit.cost]; omega)
      rw [this]
      simp [compileNodes, show j ≠ k by omega])
    simp only [compileOut, Research.B2.Circuit.eval]
    rw [h]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cases_zero]
      show xor (v k) false = _
      rw [hk', Bool.xor_false, wireLit_eval, wireLit_eval]
    · rfl

omit [Fintype ι] in
theorem compile_cost_le : ∀ {n : ℕ} (c : Research.B2.Circuit n) (env : Fin n → Lit) (k j : ℕ),
    (compileNodes (ι := ι) c env k j).cost ≤ 1 := by
  intro n c
  induction c with
  | output w => intro env k j; simp [compileNodes, Instr.cost]
  | @gate n g a b tail ih =>
    intro env k j
    simp only [compileNodes]
    split_ifs
    · simp [Instr.cost]
    · exact ih _ _ _

omit [Fintype ι] in
theorem compile_below : ∀ {n : ℕ} (c : Research.B2.Circuit n) (env : Fin n → Lit) (k : ℕ),
    (∀ i, (env i).Below k) →
    (∀ j, k ≤ j → (compileNodes (ι := ι) c env k j).Below j) ∧
      (compileOut c env k).Below (k + c.cost) := by
  intro n c
  induction c with
  | output w =>
    intro env k henv
    refine ⟨fun j _ => ?_, ?_⟩
    · simp [compileNodes, Instr.Below, Lit.Below]
    · cases w with
      | input i => exact (henv i).mono (by simp [Research.B2.Circuit.cost])
      | const b => trivial
  | @gate n g a b tail ih =>
    intro env k henv
    have henv' : ∀ i, (Fin.cases (Lit.ref k false) env : Fin (n + 1) → Lit) i |>.Below (k + 1) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · show k < k + 1
        omega
      · exact (henv j).mono (by omega)
    obtain ⟨h1, h2⟩ := ih (Fin.cases (Lit.ref k false) env) (k + 1) henv'
    have wl : ∀ w : Research.B2.Wire n, (wireLit env w).Below k := by
      intro w
      cases w with
      | input i => exact henv i
      | const b => trivial
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [compileNodes]
      split_ifs with hjk
      · subst hjk
        exact ⟨wl a, wl b⟩
      · exact h1 j (by omega)
    · have := h2
      simp only [compileOut, Research.B2.Circuit.cost]
      rw [show k + (tail.cost + 1) = k + 1 + tail.cost by omega]
      exact this

end compile

section initial

variable {N : ℕ}

/-- The form `X ↦ X i`. -/
def unitForm (i : Fin N) : Form (Fin N) := ⟨fun j => if j = i then 1 else 0, 0⟩

theorem unitForm_bit (i : Fin N) (X : Fin N → Bool) : (unitForm i).bit X = X i := by
  unfold Form.bit Form.value unitForm
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, zero_add]
  cases X i <;> decide

/-- Store the inputs, then run the circuit. -/
def Plan.initial (T : Research.B2.Circuit N) : Plan (Fin N) where
  len := N + T.cost
  node j := if h : j < N then .source (unitForm ⟨j, h⟩)
    else compileNodes T (fun i => Lit.ref i false) N j
  out := compileOut T (fun i => Lit.ref i false) N

theorem initial_valid (T : Research.B2.Circuit N) : (Plan.initial T).Valid := by
  have henv : ∀ i : Fin N, ((fun i : Fin N => Lit.ref i false) i).Below N := fun i => i.2
  obtain ⟨h1, h2⟩ := compile_below (ι := Fin N) T (fun i => Lit.ref i false) N henv
  refine ⟨fun j hj => ?_, h2⟩
  simp only [Plan.initial]
  split_ifs with h
  · trivial
  · exact h1 j (by omega)

theorem initial_computes (T : Research.B2.Circuit N) :
    (Plan.initial T).Computes [] T.eval := by
  intro X _ v hv
  have hsrc : ∀ i : Fin N, v i = X i := by
    intro i
    have := hv i (by simp [Plan.initial]; omega)
    rw [this]
    simp [Plan.initial, i.2, Instr.eval, unitForm_bit]
  have h := compile_eval X v T (fun i : Fin N => Lit.ref i false) N (by
    intro j hj hj'
    have := hv j (by simp [Plan.initial]; omega)
    rw [this]
    simp [Plan.initial, show ¬ j < N by omega])
  change (compileOut T (fun i : Fin N => Lit.ref i false) N).eval v = _
  rw [h]
  congr 1
  funext i
  simp [Lit.eval, hsrc]

theorem initial_price (T : Research.B2.Circuit N) :
    (Plan.initial T).price ≤ 6 * N + T.cost := by
  unfold Plan.price
  show ∑ j ∈ range (N + T.cost), ((Plan.initial T).node j).cost ≤ _
  rw [sum_range_add]
  have h1 : ∑ x ∈ range N, ((Plan.initial T).node x).cost = 6 * N := by
    rw [sum_congr rfl (g := fun _ => 6)]
    · simp [mul_comm]
    · intro x hx
      simp only [mem_range] at hx
      simp [Plan.initial, hx, Instr.cost]
  have h2 : ∑ x ∈ range T.cost, ((Plan.initial T).node (N + x)).cost ≤ T.cost := by
    calc ∑ x ∈ range T.cost, ((Plan.initial T).node (N + x)).cost
        ≤ ∑ _x ∈ range T.cost, 1 := by
          refine sum_le_sum fun x _ => ?_
          simp only [Plan.initial, show ¬ N + x < N by omega, dite_eq_right, not_false_eq_true]
          exact compile_cost_le (ι := Fin N) T _ _ _
      _ = T.cost := by simp
  omega

end initial

end DenseMcsp
