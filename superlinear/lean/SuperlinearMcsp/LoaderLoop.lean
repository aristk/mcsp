/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LoaderTransfer

/-!
# Loading a word-aligned prefix on the finite-control machine
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace Loader

open Block WordRead

def loadPrefix : Block 32 := repeatWhile 2 transfer

def controls (a base n : ℕ) (more : Regs 32 a) : Regs 32 a := fun i ↦
  if i = 0 then decrement a
  else if i = 1 then wordOfNat a a
  else if i = 2 then wordOfNat a n
  else if i = 3 then wordOfNat a (n*a)
  else if i = 4 then wordOfNat a (base+n)
  else if i = 8 then 0
  else more i

def setup (a base n : ℕ) (more : Regs 32 a) (D : Bits) : Store 32 a :=
  ⟨controls a base n more,Initialization.startMem D⟩

def cost (a n : ℕ) := n*(6*a+7)+1

theorem load_prefix {base : ℕ} {D : Bits} {xs : List ℕ}
    (hf : Fits a base D xs) (more : Regs 32 a) :
    ∃ z, loadPrefix.Computes (setup a base xs.length more D) (cost a xs.length) z ∧
      Range (setup a base xs.length more D) base D xs 0 z := by
  let x := setup a base xs.length more D
  have hc : Constants x := ⟨rfl,rfl,rfl⟩
  have hi : Range x base D xs xs.length x :=
    ⟨fun _ _ ↦ rfl,rfl,rfl,rfl,fun _ _ _ ↦ by omega,fun _ _ ↦ rfl⟩
  refine Block.loop (B := transfer) (i := 2) (Range x base D xs) xs.length (6*a+6)
    hi (fun _ hz ↦ hz.count.trans (word_zero a)) ?_
  intro j hj y hy
  refine ⟨?_,advance hf hc hj hy⟩
  rw [hy.count]
  exact word_nz (by have := hf.bound; omega)

theorem load_cost (ha : 1 ≤ a) (n : ℕ) : cost a n ≤ 13 * (n * a) + 1 := by
  unfold cost
  rw [← Nat.mul_assoc,Nat.mul_comm 13,Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) _

end Loader

end SuperlinearMcsp.WordBlock
