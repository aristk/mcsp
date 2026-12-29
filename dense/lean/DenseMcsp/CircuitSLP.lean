/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Model

set_option linter.unusedSectionVars false

/-!
# Straight-line form of a circuit

`Research.B2.Circuit` extends its environment at the front. Here a circuit is flattened to the
list of its gates with relative wire indices (`inl i` is the `i`-th wire of the environment,
`inr b` a constant), and its value is computed by running the list.
-/

namespace DenseMcsp

open Research.B2

/-- Relative wire reference: an index into the environment or a constant. -/
abbrev RWire := ℕ ⊕ Bool

def wireRel {n : ℕ} : Wire n → RWire
  | .input i => .inl i
  | .const b => .inr b

/-- The gates of a circuit in creation order, with relative operands. -/
def circGates : {n : ℕ} → Circuit n → List (Gate × RWire × RWire)
  | _, .output _ => []
  | _, .gate g a b tail => (g, wireRel a, wireRel b) :: circGates tail

/-- The relative index of the output wire (in the environment after all gates). -/
def circOutRel : {n : ℕ} → Circuit n → RWire
  | _, .output w => wireRel w
  | _, .gate _ _ _ tail => circOutRel tail

def lookR (env : List Bool) : RWire → Bool
  | .inl i => env.getD i false
  | .inr b => b

/-- Run the gates; every gate pushes its value at the front of the environment. -/
def runG : List (Gate × RWire × RWire) → List Bool → List Bool
  | [], env => env
  | (g, a, b) :: rest, env => runG rest (g (lookR env a) (lookR env b) :: env)

theorem length_circGates {n : ℕ} (c : Circuit n) : (circGates c).length = c.cost := by
  induction c with
  | output w => rfl
  | gate g a b tail ih => simp [circGates, Circuit.cost, ih]

theorem wire_eval_rel {n : ℕ} (w : Wire n) (ρ : Fin n → Bool) :
    w.eval ρ = lookR (List.ofFn ρ) (wireRel w) := by
  cases w with
  | input i => simp [Wire.eval, wireRel, lookR]
  | const b => rfl

theorem circuit_eval_run {n : ℕ} (c : Circuit n) (ρ : Fin n → Bool) :
    c.eval ρ = lookR (runG (circGates c) (List.ofFn ρ)) (circOutRel c) := by
  induction c with
  | output w => simp [Circuit.eval, circGates, circOutRel, runG, wire_eval_rel]
  | gate g a b tail ih =>
    simp only [Circuit.eval, circGates, circOutRel, runG]
    rw [ih, List.ofFn_succ]
    simp [wire_eval_rel]

/-- Values of the gates by name. Gate `j` reads the environment as it stands after `j` gates:
index `r < j` is gate `j - 1 - r`, otherwise the input `r - j`. -/
def gval (L : List (Gate × RWire × RWire)) (x : ℕ → Bool) (j : ℕ) : Bool :=
  match L[j]? with
  | none => false
  | some (g, a, b) =>
    g (match a with
        | .inl r => if h : r < j then gval L x (j - 1 - r) else x (r - j)
        | .inr c => c)
      (match b with
        | .inl r => if h : r < j then gval L x (j - 1 - r) else x (r - j)
        | .inr c => c)
termination_by j
decreasing_by all_goals omega

/-- Value of an operand at gate `j`, given the gate values `G` and the inputs `x`. -/
def rvAt (G : ℕ → Bool) (x : ℕ → Bool) (j : ℕ) : RWire → Bool
  | .inl r => if r < j then G (j - 1 - r) else x (r - j)
  | .inr c => c

theorem gval_eq (L : List (Gate × RWire × RWire)) (x : ℕ → Bool) (j : ℕ) :
    gval L x j = match L[j]? with
      | none => false
      | some (g, a, b) => g (rvAt (gval L x) x j a) (rvAt (gval L x) x j b) := by
  rw [gval]
  cases L[j]? with
  | none => rfl
  | some p =>
    obtain ⟨g, a, b⟩ := p
    cases a <;> cases b <;> simp [rvAt]

theorem runG_append (l1 l2 : List (Gate × RWire × RWire)) (env : List Bool) :
    runG (l1 ++ l2) env = runG l2 (runG l1 env) := by
  induction l1 generalizing env with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨g, a, b⟩ := h
    simp [runG, ih]

theorem getD_rev_range (f : ℕ → Bool) (j r : ℕ) (h : r < j) :
    ((List.range j).reverse.map f).getD r false = f (j - 1 - r) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse (by simpa using h)]
  simp [List.getElem?_range (show j - 1 - r < j by omega)]

theorem lookR_env (env : List Bool) (x : ℕ → Bool) (f : ℕ → Bool) (j : ℕ)
    (hx : ∀ i, x i = env.getD i false) (r : ℕ) :
    ((List.range j).reverse.map f ++ env).getD r false =
      if r < j then f (j - 1 - r) else x (r - j) := by
  by_cases h : r < j
  · simp only [h, ↓reduceIte]
    rw [ List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simpa using h), ← List.getD_eq_getElem?_getD]
    exact getD_rev_range f j r h
  · simp only [h, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simpa using h), ← List.getD_eq_getElem?_getD, hx]
    simp

/-- After `j` gates the environment lists the gate values, newest first, then the inputs. -/
theorem runG_take (L : List (Gate × RWire × RWire)) (env : List Bool) (x : ℕ → Bool)
    (hx : ∀ i, x i = env.getD i false) :
    ∀ j ≤ L.length, runG (L.take j) env = (List.range j).reverse.map (gval L x) ++ env := by
  intro j
  induction j with
  | zero => intro _; simp [runG]
  | succ j ih =>
    intro hj
    have hjl : j < L.length := hj
    have e1 : L.take (j + 1) = L.take j ++ [L[j]] := by
      rw [List.take_add_one]; simp [List.getElem?_eq_getElem hjl]
    rw [e1, runG_append, ih (by omega)]
    rcases hL : L[j] with ⟨g, a, b⟩
    have hg : gval L x j = g (rvAt (gval L x) x j a) (rvAt (gval L x) x j b) := by
      rw [gval_eq]
      simp [List.getElem?_eq_getElem hjl, hL]
    have ha : ∀ w : RWire, lookR ((List.range j).reverse.map (gval L x) ++ env) w =
        rvAt (gval L x) x j w := by
      intro w; cases w with
      | inl r => simp only [lookR, rvAt]; exact lookR_env env x _ j hx r
      | inr c => rfl
    simp only [runG, ha, ← hg]
    rw [List.range_succ, List.reverse_append]
    simp

/-- The input assignment as a function on all of `ℕ`. -/
def extInput {n : ℕ} (ρ : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then ρ ⟨i, h⟩ else false

theorem extInput_getD {n : ℕ} (ρ : Fin n → Bool) (i : ℕ) :
    extInput ρ i = (List.ofFn ρ).getD i false := by
  by_cases h : i < n
  · simp [extInput, h, List.getD_eq_getElem?_getD]
  · simp [extInput, h, List.getD_eq_getElem?_getD]

/-- The value of a circuit in terms of named gate values. -/
theorem circuit_eval_gval {n : ℕ} (c : Circuit n) (ρ : Fin n → Bool) :
    c.eval ρ = rvAt (gval (circGates c) (extInput ρ)) (extInput ρ) c.cost (circOutRel c) := by
  rw [circuit_eval_run]
  have h := runG_take (circGates c) (List.ofFn ρ) (extInput ρ) (extInput_getD ρ)
    (circGates c).length le_rfl
  rw [List.take_length] at h
  rw [h, length_circGates] at *
  cases hw : circOutRel c with
  | inl r => simpa [lookR, rvAt] using lookR_env (List.ofFn ρ) (extInput ρ) (gval (circGates c) (extInput ρ)) c.cost (extInput_getD ρ) r
  | inr b => rfl

end DenseMcsp
