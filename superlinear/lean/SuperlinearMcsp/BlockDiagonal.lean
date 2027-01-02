/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockProgram
import SuperlinearMcsp.GraphReduction

/-!
# One finite control suffices for diagonalization at each first scale
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


open PreparedInput VerifierGraph PrimeScale LaterScale SelfApplication
open VerifierSize (rate wordSize)

def Realization :=
  ∀ r c : ℕ, ∃ C k N, 8 ≤ C ∧ 1 ≤ k ∧ ∀ H, N ≤ H →
    ∀ (p : Program r c (wordSize H)) (s : State (Config r c (wordSize H))),
      ∃ M : Machine H (rate C k H), ∀ (Q : ℕ) (D : WordRead.Bits),
        ram M.program M.start H (wordIndex H) Q D =
          ram (code p) s H (wordIndex H) Q D

/-- The order matters: registers and control are chosen before the graph.
The bit string may describe the graph and its table banks. -/
def Evaluates (H₀ H : ℕ) (B : Block r) (regs : Regs r (wordSize H)) :=
  ∀ G : Repeated H₀ H, ∃ D : WordRead.Bits, D.length = Storage.capacity (Q H₀ H) H ∧
    ∃ (n : ℕ) (ys : List (Store r (wordSize H))), n < Q H₀ H * 2^H / 8 ∧
      B.Runs ⟨regs,Initialization.startMem D⟩ n ys ∧ (ys.length : ZMod 2) = G.eval D

def EvaluatorAt (H₀ : ℕ) :=
  ∃ (r : ℕ) (B : Block r) (N : ℕ), ∀ H, N ≤ H → ∃ regs, Evaluates H₀ H B regs

def Evaluator := ∀ H₀, FirstScale.Fixed H₀ → EvaluatorAt H₀

variable {H₀ H C k : ℕ}

theorem conflict (hs : Ready H₀ H C k)
    (test : TwoScales.Test H (Reserve.budget (Trigger.denominator H₀) H))
    {B : Block r} {regs : Regs r (wordSize H)} (hB : Evaluates H₀ H B regs)
    (M : Machine H (rate C k H)) (hm : ∀ (q : ℕ) (D : WordRead.Bits),
      ram M.program M.start H (wordIndex H) q D =
        ram (code (B.program _)) (B.initial regs) H (wordIndex H) q D) : False := by
  obtain ⟨G,hG⟩ := GraphReduction.graph hs M test
  obtain ⟨D,hD,n,ys,hn,hr,he⟩ := hB G
  have hh := hs.large
  have hi := hs.room
  have hw := (rounded (by omega : 2 ≤ H)).2.1
  have hx : checked M.program M.start H (wordIndex H) (Q H₀ H) D =
      1 + ram M.program M.start H (wordIndex H) (Q H₀ H) D :=
    RamScale.counted _ _ _ hh
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : index H₀ H ≤ H))
      (by omega) hD
  have hv : (ys.length : ZMod 2) =
      (checked M.program M.start H (wordIndex H) (Q H₀ H) D : ZMod 2) :=
    he.trans (hG D hD)
  have heq : ram M.program M.start H (wordIndex H) (Q H₀ H) D = ys.length :=
    (hm _ _).trans (B.ram_count regs D hr hn)
  rw [hx,heq,Nat.cast_add,Nat.cast_one] at hv
  have hz : (0 : ZMod 2) = 1 := add_right_cancel ((zero_add _).trans hv)
  exact zero_ne_one hz

theorem later (hr : Realization) (he : Evaluator) : Reserve.Later := by
  intro H₀ h
  obtain ⟨b⟩ := FirstScale.prepare h
  obtain ⟨r,B,N,hN⟩ := he H₀ b
  obtain ⟨C,k,T,hC,hk,hT⟩ := hr r B.pcBits
  obtain ⟨S,hS⟩ := LaterScale.eventual b hC hk
  refine ⟨N+T+S,?_⟩
  rintro H hh ⟨test⟩
  obtain ⟨regs,hb⟩ := hN H (by omega)
  obtain ⟨M,hm⟩ := hT H (by omega) (B.program _) (B.initial regs)
  exact conflict (hS H (by omega)) test hb M hm

theorem diagonal (hr : Realization) (he : Evaluator) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → Selection.sigmaDenominator j = d) ∧
      ParityProbe.Conclusions d :=
  Reserve.conditional (later hr he)

end SuperlinearMcsp.WordBlock
