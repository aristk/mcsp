/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ReadSlots
import SuperlinearMcsp.Bytecode
import SuperlinearMcsp.OpcodeSwitch

/-!
# The operands of a stored instruction are fetched from the lower bank
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace VM

open Block


structure Controls (x : Store 32 a) : Prop where
  dec : x.regs 0 = decrement a
  one : x.regs 10 = wordOfNat a 1
  base : x.regs 11 = wordOfNat a (half a)
  mask : x.regs 12 = wordOfNat a (half a-1)

structure StateAt (ro s : Data a) (pc : Word a) (x : Store 32 a) : Prop
    extends Banks ro s x, Controls x where
  cursor : x.regs 2 = pc

def slots : List (Fin 32) := [14,15,13,5,6,7,3]

structure Raw (ro s : Data a) (l : Line a) (y : Store 32 a) : Prop
    extends Banks ro s y, Controls y where
  zero : y.regs 14 = l.whenZero
  nonzero : y.regs 15 = l.whenNonzero
  imm : y.regs 13 = l.imm
  dst : y.regs 5 = top l.dst
  first : y.regs 6 = top l.x
  second : y.regs 7 = top l.y
  operation : y.regs 3 = wordOfNat a l.op.number

variable {x : Store 32 a} {ro s : Data a} {l : Line a} {pc : Word a}

theorem read_line (ha : 1 ≤ a) (h : StateAt ro s pc x) (hi : At ro pc l) :
    ∃ y, (fetchSeq slots).Computes x 15 y ∧ Raw ro s l y := by
  have hh : pc.val + slots.length ≤ 2 ^ a := hi.2.1.trans (half_lt ha).le
  have hv : ∀ j v, l.words[j]? = some v →
      wordOfNat a (x.memory (pc.val+j)) = wordOfNat a v := by
    intro j v hj
    have hu := (List.getElem?_eq_some_iff.mp hj).choose
    rw [Line.length] at hu
    have hlt : pc.val+j < 2 ^ (a-1) := by
      have hh' := hi.2.1
      unfold half at hh'
      omega
    have hf := h.lowerBank (wordOfNat (a-1) (pc.val+j))
    rw [word_val hlt,hi.2.2 _ _ hj] at hf
    exact hf
  obtain ⟨y,hy,hy'⟩ := fetched slots l.words (by decide) (by decide) (by decide)
    rfl hh (h.cursor.trans (word_equal pc).symm) h.one hv
  have hf (i : Fin 32) (v : Word a) (he : (i,v.val) ∈ slots.zip l.words) :
      y.regs i = v := (hy'.copied _ _ he).trans (word_equal v)
  have hc : Controls y := ⟨(hy'.fixed _ (by decide) (by decide)).trans h.dec,
    (hy'.fixed _ (by decide) (by decide)).trans h.one,
    (hy'.fixed _ (by decide) (by decide)).trans h.base,
    (hy'.fixed _ (by decide) (by decide)).trans h.mask⟩
  have hb : Banks ro s y := ⟨fun i ↦ by rw [hy'.memory,h.lowerBank],
    fun i ↦ by rw [hy'.memory,h.upperBank]⟩
  refine ⟨y,hy,hb,hc,hf _ _ ?_,hf _ _ ?_,hf _ _ ?_,hf _ _ ?_,hf _ _ ?_,hf _ _ ?_,
    hy'.copied _ _ ?_⟩ <;> simp [slots,Line.words]

end VM

end SuperlinearMcsp.WordBlock
