/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Initialization

/-!
# Nondeterministic RAM paths and their fixed-length encodings

A slot contains one word. An ordinary instruction must receive zero and all
words after halt are forced to zero. A word guess can use the entire alphabet.
The number of accepting padded tapes is exactly the number of paths in the
branching execution. A fresh selector bit adds one distinguished path.
-/

namespace SuperlinearMcsp.ChoiceTape

open Execution Memory Initialization WordRead

variable {σ : Type}

inductive Instruction (σ : Type) where
  | guess (next : Nat → State σ)
  | ordinary (action : Step σ)

abbrev Code (σ : Type) := σ → Instruction σ

def runPaths (p : Code σ) (W : Nat) : Nat → State σ → Mem → Nat
  | _, .halt b, _ => b.toNat
  | 0, .live _, _ => 0
  | n + 1, .live r, m =>
    match p r with
    | .guess next => ((List.range W).map fun a ↦ runPaths p W n (next a) m).sum
    | .ordinary (.internal s) => runPaths p W n s m
    | .ordinary (.load i next) => runPaths p W n (next (m i)) m
    | .ordinary (.store i v s) => runPaths p W n s (fun a ↦ if a = i then v else m a)

abbrev Tape := List Nat

def pack : State σ → Tape → State (σ × Tape)
  | .halt b, rest => .halt (b && decide (rest = List.replicate rest.length 0))
  | .live r, rest => .live (r, rest)

def advance (rest : Tape) : Step σ → Step (σ × Tape)
  | .internal s => .internal (pack s rest)
  | .load i next => .load i (fun v ↦ pack (next v) rest)
  | .store i v s => .store i v (pack s rest)

def fixed (p : Code σ) : Program (σ × Tape) := fun (r, tape) ↦
  match tape with
  | [] => .internal (.halt false)
  | word :: rest =>
    match p r with
    | .guess next => .internal (pack (next word) rest)
    | .ordinary action => if word = 0 then advance rest action else .internal (.halt false)

def accept (p : Code σ) (n t : Nat) (s : State σ) (m : Mem) (tape : Tape) :=
  (execute (fixed p) n t (pack s tape) m).accept.toNat

def count (W : Nat) : Nat → (Tape → Nat) → Nat
  | 0, f => f []
  | n + 1, f => ((List.range W).map fun a ↦ count W n fun xs ↦ f (a :: xs)).sum

theorem none (W n : Nat) : count W n (fun _ ↦ 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count]
    simp only [ih]
    generalize List.range W = xs
    induction xs <;> simp [*]

theorem first_only {W : Nat} (hW : 0 < W) (f : Nat → Nat)
    (h : ∀ a, a ≠ 0 → f a = 0) : ((List.range W).map f).sum = f 0 := by
  cases W with
  | zero => contradiction
  | succ W =>
    have he (as : List Nat) (hp : ∀ a ∈ as, a ≠ 0) : (as.map f).sum = 0 := by
      induction as with
      | nil => rfl
      | cons a as ih =>
        rw [List.map_cons, List.sum_cons, h a (hp a (by simp)),
          ih (fun i hi ↦ hp i (List.mem_cons_of_mem _ hi)), Nat.zero_add]
    rw [List.range_eq_range', List.range'_succ, List.map_cons, List.sum_cons, he, Nat.add_zero]
    intro a ha
    rw [List.mem_range'_1] at ha
    omega

variable {W : Nat}

theorem halt_count (hW : 0 < W) (n : Nat) (b : Bool) :
    count W n (fun xs ↦ (b && decide (xs = List.replicate xs.length 0)).toNat) = b.toNat := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count, first_only hW]
    · simpa only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] using ih
    · intro a ha
      simp only [List.length_cons, List.replicate_succ, List.cons.injEq, ha, false_and,
        decide_false, Bool.and_false, Bool.toNat_false, none]

theorem ordinary (p : Code σ) {r : σ} {op : Step σ} (ho : p r = .ordinary op)
    (hW : 0 < W) (n t : Nat) (m : Mem) :
    count W (n + 1) (accept p (n + 1) t (.live r) m) =
      count W n fun rest ↦
        (match op with
        | .internal s => accept p n (t + 1) s m rest
        | .load i next => accept p n (t + 1) (next (m i)) m rest
        | .store i v s => accept p n (t + 1) s (fun a ↦ if a = i then v else m a) rest) := by
  rw [count, first_only hW]
  · cases op <;> simp [accept, pack, fixed, ho, execute, advance, emit]
    rfl
  · intro a ha
    simp [accept, pack, fixed, ho, execute, ha, none]

theorem paths (p : Code σ) (hW : 0 < W) (n t : Nat) (s : State σ) (m : Mem) :
    count W n (accept p n t s m) = runPaths p W n s m := by
  induction n generalizing s m t with
  | zero =>
    cases s <;> simp [count, accept, runPaths, execute, pack]
  | succ n ih =>
    cases s with
    | halt b =>
      rw [runPaths]
      exact halt_count hW (n + 1) b
    | live r =>
      rw [runPaths]
      cases he : p r with
      | guess next =>
        rw [count]
        apply congrArg List.sum
        apply List.map_congr_left
        intro a _
        have hh : (fun rest ↦ accept p (n + 1) t (.live r) m (a :: rest)) =
            accept p n (t + 1) (next a) m := by
          funext rest
          simp [accept, pack, fixed, he, execute]
        rw [hh, ih]
      | ordinary op =>
        rw [ordinary p he hW]
        cases op <;> exact ih _ _ _

/-- The selected immediate branch has one legal continuation, even on timeout. -/
theorem extra (p : Code σ) (hW : 0 < W) (n : Nat) (s : State σ) (m : Mem) :
    count W n (accept p n 1 (.halt true) m) + count W n (accept p n 1 s m) =
      1 + runPaths p W n s m := by
  rw [paths p hW, paths p hW, runPaths]
  rfl

end SuperlinearMcsp.ChoiceTape
