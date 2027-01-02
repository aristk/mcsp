/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WordBlock

/-!
# Compiling a relocated block and counting its normal exits
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace Block

variable (B : Block r)

def pcBits := Fintype.card (Option B.Label)

def addresses : Option B.Label ↪ PC B.pcBits :=
  (Function.Embedding.nonempty_of_card_le (show Fintype.card (Option B.Label) ≤
    Fintype.card (PC B.pcBits) by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le)).some

def loc (i : B.Label) := B.addresses (some i)
def out := B.addresses none

def program (a : ℕ) : Program r B.pcBits a where
  start := B.loc B.first
  instruction pc :=
    match Function.partialInv B.addresses pc with
    | some (some i) => B.atLabel B.loc B.out i
    | _ => .halt true

theorem installed : B.Installed (B.program a) B.loc B.out := by
  intro i
  simp only [program,loc,Function.partialInv_left B.addresses.injective]

theorem accepts : (B.program a).instruction B.out = .halt true := by
  simp only [program,out,Function.partialInv_left B.addresses.injective]

def initial (regs : Regs r a) : State (Config r B.pcBits a) := .live ⟨B.loc B.first,regs⟩

theorem accepting (y : Store r a) (hn : 0 < n) :
    paths (B.program a) B.out y n = 1 := by
  cases n with
  | zero => omega
  | succ n => rw [paths,evalPaths,accepts]; rfl

theorem counts {x : Store r a} {ys : List (Store r a)} (h : B.Runs x n ys)
    (ht : n < t) :
    evalPaths (B.program a) (2^a) t (B.initial x.regs) x.memory = ys.length := by
  have hh := h (B.program a) B.loc B.out B.installed t ht.le (fun _ ↦ 1)
    (fun y _ _ hu _ ↦ B.accepting y (by omega))
  refine hh.trans ?_
  clear h hh
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]

theorem ram_count {H k Q : ℕ} {ys : List (Store r (WordRead.wordWidth k))}
    (regs : Regs r (WordRead.wordWidth k)) (D : WordRead.Bits)
    (h : B.Runs ⟨regs,Initialization.startMem D⟩ n ys)
    (ht : n < Q * 2^H / 8) :
    SelfApplication.ram (code (B.program _)) (B.initial regs) H k Q D = ys.length := by
  rw [ram_paths]
  exact B.counts h ht

end Block

end SuperlinearMcsp.WordBlock
