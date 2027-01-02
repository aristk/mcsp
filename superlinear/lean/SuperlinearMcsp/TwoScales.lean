/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SelfApplication
import SuperlinearMcsp.ScaleTransfer

/-!
# The two routing lengths and the prepared input

The short test and its gate trace are fixed before the threshold for
the second length. A single program implements the evaluator on its
permitted inputs. The network has to simulate this very program on
all inputs of the selected size. There is no assumption about tests
at intervening lengths.
-/

namespace SuperlinearMcsp.TwoScales

open WordRead Accounting Forest SelfApplication Selection

/-- A routing test, including the forced internal gate values. -/
structure Test (H cap : ℕ) where
  privateBits : ℕ
  circuit : Research.B2.Circuit (Router.inputs H + privateBits)
  fits : Router.inputs H + privateBits + circuit.cost ≤ cap
  raw : Enumeration.Exact (Router.inputs H) privateBits circuit (Router.check H)

theorem Test.exact {H b : ℕ} (t : Test H b) : ShiftLeg.Exact (TestField.trace t.circuit) :=
  TestField.exact t.circuit t.raw

theorem Test.feasible {H b : ℕ} (t : Test H b) :
    Enumeration.Feasible (Router.inputs H) b (Router.check H) :=
  ⟨t.privateBits,t.circuit,t.fits,t.raw⟩

theorem test_exists {H b : ℕ}
    (h : Enumeration.Feasible (Router.inputs H) b (Router.check H)) : Nonempty (Test H b) := by
  obtain ⟨r,c,hc,he⟩ := h
  exact ⟨⟨r,c,hc,he⟩⟩

structure Layout (H : ℕ) where
  k : ℕ
  Q : ℕ
  width : ℕ
  format : Control.Format
  kernel : Weighted.Kernel 2
  plan : Bits
  tail : Bits
  decode : Bits → Bits → Option Wiring
  room : Room format H k Q 2 plan tail
  table : Evaluator.Fits format H
  blockBound : Q ≤ 2^H
  wordBound : 2*H ≤ wordWidth k

variable {H H₀ : ℕ}

def Layout.input (d : Layout H) :=
  description d.kernel d.format H d.k d.Q d.plan d.tail

def Layout.Valid (d : Layout H) := ∀ a, a.length = d.width → ∀ w,
  d.decode d.input a = some w → Ready w d.format H

/-- The state type and program do not vary with either routing test. -/
structure EvaluatorProgram where
  Reg : Type
  code : ChoiceTape.Code Reg
  start : Execution.State Reg
  accepts : ∀ H, Layout H → Prop

def Implements (P : EvaluatorProgram) := ∀ (H : ℕ) (d : Layout H), P.accepts H d →
  (ram P.code P.start H d.k d.Q d.input : ZMod 2) =
    evaluate d.format H d.k d.width d.plan.length d.decode d.input

def Represents (P : EvaluatorProgram) (d : Layout H) := ∀ D, D.length = Storage.capacity d.Q H →
  (checked P.code P.start H d.k d.Q D : ZMod 2) =
    WeightedForest.network d.kernel d.format d.width (d.decode D)

def LaterBudget (H₀ H : ℕ) := CompileValue.allowance (Trigger.denominator H₀) H

/-- This is where the gate-level verifier, the layout construction and
its size bounds still have to be supplied. -/
def Compression (P : EvaluatorProgram) :=
  ∀ (H₀ : ℕ), 2^50 ≤ H₀.log2 → Test H₀ (cap H₀) → ∃ M, ∀ (H : ℕ), M ≤ H →
    Test H (LaterBudget H₀ H) → ∃ d : Layout H, P.accepts H d ∧ d.Valid ∧ Represents P d

theorem later {P : EvaluatorProgram} (hi : Implements P) (hc : Compression P) :
    ScaleTransfer.Later := by
  intro H₀ h₀
  obtain ⟨first⟩ := test_exists h₀.2
  obtain ⟨M,hM⟩ := hc H₀ h₀.1 first
  refine ⟨max 4 M,?_⟩
  intro H hH h
  obtain ⟨second⟩ := test_exists h
  obtain ⟨d,hP,hv,hr⟩ := hM H (by omega) second
  exact incompatible d.kernel d.room d.table (by omega) d.blockBound d.wordBound
    d.decode P.code P.start hv (hi H d hP) hr

theorem reduction {P : EvaluatorProgram} {C h₀ : ℕ} (build : CompileValue.Compiler C h₀)
    (hi : Implements P) (hc : Compression P) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → sigmaDenominator j = d) ∧
      Claims.UniformAt (d : ℝ)⁻¹ ∧ Claims.FixedAt (d : ℝ)⁻¹ :=
  ScaleTransfer.conditional build (later hi hc)

end SuperlinearMcsp.TwoScales
