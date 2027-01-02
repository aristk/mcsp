/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ProgramEvaluation

/-!
# Straight-line blocks, branching and loops in the finite-control word machine
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}

/-- The state between instructions. Memory remains a function on natural
addresses. Only the low a bits of an address can be used by a program. -/
structure Store (r a : ℕ) where
  regs : Regs r a
  memory : Mem

abbrev PC (c : ℕ) := Fin (2 ^ c)

def paths (p : Program r c a) (pc : PC c) (x : Store r a) (fuel : ℕ) :=
  evalPaths p (2^a) fuel (.live ⟨pc,x.regs⟩) x.memory

/-- Labels are finite and independent of the word length. Relocation
receives the address of every label and of the normal exit. -/
structure Block (r : ℕ) where
  Label : Type
  [finite : Fintype Label]
  first : Label
  atLabel : ∀ {c a : ℕ}, (Label → PC c) → PC c → Label → Instruction r c a

attribute [instance] Block.finite

namespace Block

variable (B : Block r)

def Installed (p : Program r c a) (f : B.Label → PC c) (out : PC c) :=
  ∀ i, p.instruction (f i) = B.atLabel f out i

def thenDo (A B : Block r) : Block r where
  Label := A.Label ⊕ B.Label
  first := .inl A.first
  atLabel f out := Sum.elim (A.atLabel (f ∘ Sum.inl) (f (.inr B.first)))
    (B.atLabel (f ∘ Sum.inr) out)

def branch (i : Fin r) (Z N : Block r) : Block r where
  Label := Unit ⊕ Z.Label ⊕ N.Label
  first := .inl ()
  atLabel f out := Sum.elim
    (fun _ ↦ .branchZero i (f (.inr (.inl Z.first))) (f (.inr (.inr N.first))))
    (Sum.elim (Z.atLabel (fun k ↦ f (.inr (.inl k))) out)
      (N.atLabel (fun k ↦ f (.inr (.inr k))) out))

def repeatWhile (i : Fin r) (B : Block r) : Block r where
  Label := Unit ⊕ B.Label
  first := .inl ()
  atLabel f out := Sum.elim (fun _ ↦ .branchZero i out (f (.inr B.first)))
    (B.atLabel (f ∘ Sum.inr) (f (.inl ())))

def single (op : ∀ {c a : ℕ}, PC c → Instruction r c a) : Block r where
  Label := Unit
  first := ()
  atLabel _ out _ := op out

def skip : Block r := single (fun out ↦ .jump out)
def reject : Block r := single (fun _ ↦ .halt false)
def draw (i : Fin r) : Block r := single (fun out ↦ .guess i out)

def Runs (x : Store r a) (n : ℕ) (ys : List (Store r a)) : Prop :=
  ∀ ⦃c⦄ (p : Program r c a) (f : B.Label → PC c) (out : PC c),
    B.Installed p f out → ∀ fuel, n ≤ fuel → ∀ g : Store r a → ℕ,
    (∀ y ∈ ys, ∀ t, fuel - n ≤ t → t ≤ fuel → paths p out y t = g y) →
    paths p (f B.first) x fuel = (ys.map g).sum

abbrev Computes (x : Store r a) (n : ℕ) (y : Store r a) := B.Runs x n [y]

end Block

end SuperlinearMcsp.WordBlock
