/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlankScanCost
import SuperlinearMcsp.CodeShortCompiler
import SuperlinearMcsp.PeelMoves

/-!
# From an ordinary sparse relation circuit to an exact routing test

This is the deterministic input case of Proposition 9. The output is a
parity test. The cost includes primary bits, private bits and binary gates.
All choices of code, compaction, wiring and fixed lists are internal.
-/

noncomputable section

namespace SuperlinearMcsp.RoutingCompiler

open Research.B2 CompileValue Transfer ShortCompiler Enumeration
open Claims Selection

set_option exponentiation.threshold 300

theorem collectors : Collectors 340 := by
  intro m q w u _ _ _ hu E
  rw [← Nat.mul_assoc]
  exact PeelMoves.deterministicCollector_moves E u hu

def constant : ℕ := 28 * multiplier 65568 340 + 2

theorem constant_eq : constant = 3760160770 := by decide

theorem compiler : Compiler constant 0 :=
  ShortCompiler.compiler CodeShortCompiler.encoders collectors blankScans

variable {h w A : ℕ} {R : Circuit (2^h*w + 2^h*w)}

theorem transfer (hh : 256 ≤ h) (hw : 2^267*h ≤ w) (hr : Admits (2^h) w R) :
    Feasible (Router.inputs (wordBits h)) (constant * batch h * (R.cost + 2^h*w))
      (Router.check (wordBits h)) :=
  compiler.transfer (Nat.zero_le h) hh hw hr

/-- A direct one-length implication with the dyadic allowance at H. -/
theorem one_length (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    (ha : 0 < A) (hn : cutoff constant A ≤ (wordBits h).log2)
    (hr : Admits (2^h) w R)
    (hs : R.cost + 2^h*w ≤ 2^h*h*2^(h.log2/(8*A)+1)) :
    Feasible (Router.inputs (wordBits h)) (allowance A (wordBits h))
      (Router.check (wordBits h)) := by
  obtain ⟨r,g,hg,he⟩ := transfer hh hw hr
  exact ⟨r,g,route hh ha hn hg hs,he⟩

theorem excluded (ha : 0 < A) (he : Excludes A) :
    ∃ n, Discrete (8*A) n := compiler.sparse ha he

theorem no_first (none : ∀ H, ¬ Admissible H) :
    UniformAt (↑(2^44 : ℕ) : ℝ)⁻¹ := by
  rw [show (2:ℕ)^44 = 8*2^41 by decide]
  exact ScaleTransfer.uniform_at compiler (by decide : 0 < 2^41) (ScaleTransfer.no_first none)

theorem one_witness {H : ℕ} (h : Admissible H) (he : Excludes (Trigger.denominator H)) :
    UniformAt (↑(2^27*H : ℕ) : ℝ)⁻¹ := by
  have hh := h.1
  have hl := Nat.log2_le_self H
  rw [show 2^27*H = 8*Trigger.denominator H by unfold Trigger.denominator; omega]
  exact ScaleTransfer.uniform_at compiler (by unfold Trigger.denominator; omega) he

theorem conditional (later : ScaleTransfer.Later) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → sigmaDenominator j = d) ∧
      UniformAt (d : ℝ)⁻¹ ∧ FixedAt (d : ℝ)⁻¹ :=
  ScaleTransfer.conditional compiler later

theorem reduction {P : TwoScales.EvaluatorProgram} (hi : TwoScales.Implements P)
    (hc : TwoScales.Compression P) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → sigmaDenominator j = d) ∧
      UniformAt (d : ℝ)⁻¹ ∧ FixedAt (d : ℝ)⁻¹ :=
  TwoScales.reduction compiler hi hc

end SuperlinearMcsp.RoutingCompiler
