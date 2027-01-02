/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.VerifierScale
import SuperlinearMcsp.VerifierSound

/-!
# A single repeated factor graph for all inputs of this length

The input format and word size agree with the self-application theorem.
The repeated block uses fixed masks and at most three ports per vertex.
Its labels do not depend on the input string or the guessed trajectory.
-/

noncomputable section

namespace SuperlinearMcsp.VerifierGraph

open ChoiceTape Execution ParityCost ScheduledRam PrimeScale
open XorNetwork VerifierPanel LocalVerifier
open scoped Classical

variable {A H ℓ R a : ℕ} {σ : Type}

structure Graph (ℓ H m : ℕ) where
  M : Type
  [finite : Fintype M]
  shift : M → Router.Word ℓ
  block : FactorNet.Net (Interface (Input ℓ H) M) (ZMod 2)
  order : block.order = m

attribute [instance] Graph.finite

namespace Graph

variable {m : ℕ} (G : Graph ℓ H m)

def network := lift G.shift G.block

theorem size : G.network.order = 2^ℓ*m := by
  rw [network,XorNetwork.order,G.order]

def eval (D : WordRead.Bits) : ZMod 2 :=
  G.network.eval (Function.uncurry (input (prefixBits (2^ℓ*given H) D)))

end Graph

structure Machine (H R : ℕ) where
  Reg : Type
  [finite : Fintype Reg]
  program : Code Reg
  start : State Reg
  pins : Ports (State Reg)
  bits : ℕ
  limit : bits ≤ R*H
  layout : Codec pins bits (R*H)
  compact : Compact pins (R*H)
  step : TickCost.InstructionCost pins program (VerifierSize.wordSize H) (R*H)

attribute [instance] Machine.finite

def Equivalent (p : Code σ) (q : State σ) (G : Graph ℓ H (VerifierSize.count A H)) :=
  ∀ D, D.length = Storage.capacity (2^ℓ) H →
    G.eval D = (SelfApplication.checked p q H (wordIndex H) (2^ℓ) D : ZMod 2)

def memory (ℓ H : ℕ) :=
  ∃ r : Check ℓ H (VerifierSize.wordSize H),
    (∀ hs : 0 < blockSize H, Exact r hs) ∧
    ReplayCost r (VerifierSize.replay ℓ (blockSize H) (VerifierSize.wordSize H+1))

set_option synthInstance.maxSize 2048

theorem compile (machine : Machine H R) (test : TwoScales.Test H (Reserve.budget A H))
    (hh : 4 ≤ H) (hi : 2*ℓ+1 ≤ H) (he : ℓ+1 ≤ R)
    (h : 32768*R ≤ 2^(H.log2 / (4*A)))
    (ha : TickCost.Addition (VerifierSize.wordSize H+1) (5*(VerifierSize.wordSize H+1)))
    (hr : memory ℓ H) :
    ∃ G : Graph ℓ H (VerifierSize.count A H),
      Equivalent machine.program machine.start G := by
  obtain ⟨r,hu,hw⟩ := hr
  have hc := VerifierSize.fits hh hi he machine.limit le_rfl le_rfl le_rfl h
  obtain ⟨_,hs,ht⟩ := rounded (by omega : 2 ≤ H)
  obtain ⟨M,fin,d,B,_,hb,_,hv⟩ := VerifierPanel.realize hh machine.step ha machine.start hi
    machine.layout machine.compact hw test ht hc
  let G : Graph ℓ H (VerifierSize.count A H) := ⟨M,d,B,hb⟩
  refine ⟨G,?_⟩
  intro D hD
  let x := prefixBits (2^ℓ*given H) D
  have hx : List.ofFn x = D := RouterPins.restore D hD
  have hz := VerifierPanel.evaluate machine.program machine.start x hh hi
    (by omega : 2*H ≤ WordRead.wordWidth (wordIndex H)) (hu _)
  rw [hx] at hz
  exact (hv (input x)).trans hz

end SuperlinearMcsp.VerifierGraph
