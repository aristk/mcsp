/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Transposition principle for in-place XOR programs

A program is a list of operations `(a, b)` acting on a state `s : Fin N → 𝔽₂` by
`s_b ← s_b + s_a`. Reading the program backwards with every operation swapped computes the
transposed map with the same number of operations (§4.3, "Cost in both directions").
-/

namespace DenseMcsp

open Finset

variable {N : ℕ}

/-- One in-place XOR: add the cell `a` into the cell `b`. -/
def applyOp (op : Fin N × Fin N) (s : Fin N → ZMod 2) : Fin N → ZMod 2 :=
  Function.update s op.2 (s op.2 + s op.1)

/-- Run a program from left to right. -/
def runProg : List (Fin N × Fin N) → (Fin N → ZMod 2) → (Fin N → ZMod 2)
  | [], s => s
  | op :: P, s => runProg P (applyOp op s)

/-- The transposed program: reversed and with every operation swapped. -/
def transProg (P : List (Fin N × Fin N)) : List (Fin N × Fin N) :=
  (P.map Prod.swap).reverse

theorem transProg_length (P : List (Fin N × Fin N)) : (transProg P).length = P.length := by
  simp [transProg]

theorem update_eq_add_single (s : Fin N → ZMod 2) (b : Fin N) (v : ZMod 2) :
    Function.update s b v = s + Pi.single b (v - s b) := by
  ext i
  by_cases h : i = b
  · subst h; simp
  · simp [h]

theorem dot_update (s t : Fin N → ZMod 2) (b : Fin N) (v : ZMod 2) :
    Function.update s b v ⬝ᵥ t = s ⬝ᵥ t + (v - s b) * t b := by
  rw [update_eq_add_single, add_dotProduct]
  simp [dotProduct, Pi.single_apply]

theorem dot_update_right (s t : Fin N → ZMod 2) (b : Fin N) (v : ZMod 2) :
    s ⬝ᵥ Function.update t b v = s ⬝ᵥ t + s b * (v - t b) := by
  rw [dotProduct_comm, dot_update, dotProduct_comm]
  ring

theorem applyOp_dot (op : Fin N × Fin N) (s t : Fin N → ZMod 2) :
    applyOp op s ⬝ᵥ t = s ⬝ᵥ applyOp op.swap t := by
  obtain ⟨a, b⟩ := op
  simp only [applyOp, Prod.swap]
  rw [dot_update, dot_update_right]
  ring

theorem runProg_append (P Q : List (Fin N × Fin N)) (s : Fin N → ZMod 2) :
    runProg (P ++ Q) s = runProg Q (runProg P s) := by
  induction P generalizing s with
  | nil => rfl
  | cons op P ih => simp [runProg, ih]

theorem runProg_dot (P : List (Fin N × Fin N)) (s t : Fin N → ZMod 2) :
    runProg P s ⬝ᵥ t = s ⬝ᵥ runProg (transProg P) t := by
  induction P generalizing s t with
  | nil => simp [runProg, transProg]
  | cons op P ih =>
    have h1 : transProg (op :: P) = transProg P ++ [op.swap] := by
      simp [transProg]
    rw [h1, runProg_append]
    simp only [runProg]
    rw [ih, applyOp_dot]

end DenseMcsp
