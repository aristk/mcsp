/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LoaderShift

/-!
# A counted loop reads an arbitrary consecutive word, including its leading zeroes
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace Loader

open Block WordRead

def readOne : Block 32 :=
  ((copyReg 5 1).thenDo (copyReg 6 8)).thenDo (repeatWhile 5 shiftIn)

structure Loaded (x : Store 32 a) (start v : ℕ) (y : Store 32 a) : Prop where
  memory : y.memory = x.memory
  fixed : Stable x y
  addr : y.regs 3 = wordOfNat a start
  data : y.regs 6 = wordOfNat a v

structure Constants (x : Store 32 a) : Prop where
  neg : x.regs 0 = decrement a
  size : x.regs 1 = wordOfNat a a
  zero : x.regs 8 = 0

variable {x : Store 32 a} {start : ℕ} {bs : Bits}

theorem read_one (h : Constants x) (hi : x.regs 3 = wordOfNat a (start+a))
    (ha : start+a ≤ 2 ^ a) (hb : bs.length = a)
    (hm : ∀ j, ∀ hj : j < bs.length, x.memory (start+j) = bs[j].toNat) :
    ∃ z, readOne.Computes x (6*a+3) z ∧ Loaded x start (encode bs) z := by
  let y := (x.put 5 (x.regs 1)).put 6 (x.regs 8)
  have hc : ((copyReg 5 1).thenDo (copyReg 6 8)).Computes x 2 y :=
    (copyReg_eq 5 1 x).thenCompute (copyReg_eq 6 8 _)
  have hinit : Reading x start bs a y := by
    refine ⟨rfl,?_,?_,?_,?_⟩
    · intro i _ h₅ h₆ _
      simp only [y,put_ne _ _ h₆,put_ne _ _ h₅]
    · simp (disch := decide) only [y,put_ne,hi]
    · simp (disch := decide) only [y,put_ne,put_eq,h.size]
    · rw [show y.regs 6 = x.regs 8 from put_eq ..,h.zero,
        List.drop_eq_nil_of_le hb.le,encode,word_zero]
  have hz : ∀ z, Reading x start bs 0 z → z.regs 5 = 0 :=
    fun _ e ↦ e.count.trans (word_zero a)
  have hlt : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨z,hz',hz''⟩ := Block.loop (B := shiftIn) (Reading x start bs) a 5
    hinit hz (by
      intro j hj w hw
      refine ⟨hw.count.symm ▸ word_nz (by omega : j+1 < 2 ^ a),?_⟩
      exact shift_in hw h.neg (by omega) (by omega) (hm j (by omega)))
  exact ⟨z,(hc.thenCompute hz').mono (by omega),hz''.memory,hz''.fixed,hz''.addr,
    by simpa only [List.drop_zero] using hz''.acc⟩

end Loader

end SuperlinearMcsp.WordBlock
