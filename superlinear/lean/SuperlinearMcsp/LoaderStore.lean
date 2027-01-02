/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LoaderWord
import SuperlinearMcsp.LoaderSource

/-!
# One iteration of the program loader preserves every other word
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace Loader

open Block WordRead

def place : Block 32 :=
  ((plus 4 4 0).thenDo (save 4 6)).thenDo (plus 2 2 0)

def Preserved (x y : Store 32 a) := ∀ i, i.val < 2 ∨ 8 ≤ i.val → y.regs i = x.regs i

structure Advanced (x : Store 32 a) (start dst j v : ℕ) (z : Store 32 a) : Prop where
  fixed : Preserved x z
  count : z.regs 2 = wordOfNat a j
  addr : z.regs 3 = wordOfNat a start
  dest : z.regs 4 = wordOfNat a dst
  saved : z.memory dst = v
  other : ∀ i, i ≠ dst → z.memory i = x.memory i

variable {x y : Store 32 a} {start dst j v : ℕ}

theorem store_one (h : Loaded x start v y) (hd : x.regs 0 = decrement a)
    (hj : x.regs 2 = wordOfNat a (j+1)) (hw : x.regs 4 = wordOfNat a (dst+1))
    (ha : dst < 2^a) (hv : v < 2^a) :
    ∃ z, place.Computes y 3 z ∧ Advanced x start dst j v z := by
  have hn : y.regs 0 = decrement a := (h.fixed _ (by decide)
    (by decide) (by decide) (by decide)).trans hd
  have hc : y.regs 2 = wordOfNat a (j+1) := (h.fixed _ (by decide)
    (by decide) (by decide) (by decide)).trans hj
  have ho : y.regs 4 = wordOfNat a (dst+1) := (h.fixed _ (by decide)
    (by decide) (by decide) (by decide)).trans hw
  have hh := ((plus_eq 4 4 0 y).thenCompute (save_eq 4 6 _)).thenCompute (plus_eq 2 2 0 _)
  have he : add a (y.regs 4) (y.regs 0) = wordOfNat a dst := by rw [ho,hn,word_dec]
  rw [he] at hh
  refine ⟨_,hh,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have h₂ : i ≠ 2 := by omega
    have h₄ : i ≠ 4 := by omega
    rw [put_ne _ _ h₂]
    change (y.put 4 (wordOfNat a dst)).regs i = _
    rw [put_ne _ _ h₄]
    exact h.fixed _ (by omega) (by omega) (by omega) (by omega)
  · rw [put_eq]
    change add a ((y.put 4 (wordOfNat a dst)).regs 2) ((y.put 4 (wordOfNat a dst)).regs 0) = _
    simp (disch := decide) only [put_ne,hc,hn,word_dec]
  · rw [put_ne _ _ (by decide)]
    change (y.put 4 (wordOfNat a dst)).regs 3 = _
    rw [put_ne _ _ (by decide),h.addr]
  · rw [put_ne _ _ (by decide)]
    exact put_eq y 4 (wordOfNat a dst)
  · simp (disch := decide) only [put_mem,Store.save,put_eq,put_ne,word_val ha,
      h.data,word_val hv,ite_true]
  · intro i hi
    simp only [put_mem,Store.save,put_eq,word_val ha,ite_eq_right hi,h.memory]

end Loader

end SuperlinearMcsp.WordBlock
