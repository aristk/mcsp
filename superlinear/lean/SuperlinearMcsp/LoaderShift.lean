/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockInvariant
import SuperlinearMcsp.Packet

/-!
# Packing the bits of one word, high bit first
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace Loader

open Block WordRead

def shiftIn : Block 32 :=
  ((((plus 3 3 0).thenDo (fetch 7 3)).thenDo (plus 6 6 6)).thenDo
    (plus 6 6 7)).thenDo (plus 5 5 0)

def Stable (x y : Store 32 a) : Prop :=
  ∀ i, i ≠ 3 → i ≠ 5 → i ≠ 6 → i ≠ 7 → y.regs i = x.regs i

structure Reading (x : Store 32 a) (start : ℕ) (bs : Bits) (j : ℕ)
    (y : Store 32 a) : Prop where
  memory : y.memory = x.memory
  fixed : Stable x y
  addr : y.regs 3 = wordOfNat a (start+j)
  count : y.regs 5 = wordOfNat a j
  acc : y.regs 6 = wordOfNat a (encode (bs.drop j))

theorem append_bit {bs : Bits} {j : ℕ} (hj : j < bs.length) :
    encode (bs.drop (j+1)) + encode (bs.drop (j+1)) + bs[j].toNat =
      encode (bs.drop j) := by
  rw [List.drop_eq_getElem_cons hj,encode]
  omega

variable {x y : Store 32 a} {start j : ℕ} {bs : Bits}

theorem shift_in (h : Reading x start bs (j+1) y)
    (hd : x.regs 0 = decrement a) (hj : j < bs.length)
    (ha : start+j < 2 ^ a) (hm : x.memory (start+j) = bs[j].toNat) :
    ∃ z, shiftIn.Computes y 5 z ∧ Reading x start bs j z := by
  have hh := ((((plus_eq 3 3 0 y).thenCompute (fetch_eq 7 3 _)).thenCompute
    (plus_eq 6 6 6 _)).thenCompute (plus_eq 6 6 7 _)).thenCompute (plus_eq 5 5 0 _)
  have hz : y.regs 0 = decrement a := (h.fixed _ (by decide) (by decide)
    (by decide) (by decide)).trans hd
  refine ⟨_,hh,h.memory,?_,?_,?_,?_⟩
  · intro i i₁ i₂ i₃ i₄
    simp only [put_ne _ _ i₁, put_ne _ _ i₂, put_ne _ _ i₃, put_ne _ _ i₄]
    exact h.fixed _ i₁ i₂ i₃ i₄
  · simp (disch := decide) only [put_ne,put_eq,h.addr,hz,← Nat.add_assoc,word_dec]
  · simp (disch := decide) only [put_ne,put_eq,h.count,hz,word_dec]
  · simp (disch := decide) only [put_ne,put_eq,put_mem,h.memory,h.addr,h.acc,hz,
      ← Nat.add_assoc,word_dec,word_val ha,hm,word_add,append_bit hj]

end Loader

end SuperlinearMcsp.WordBlock
