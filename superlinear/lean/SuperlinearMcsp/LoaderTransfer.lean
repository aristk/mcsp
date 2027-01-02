/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LoaderStore

/-!
# A RAM iteration copies one aligned row from a bit-addressed input
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace Loader

open Block WordRead

def transfer := readOne.thenDo place

structure Range (x : Store 32 a) (base : ℕ) (D : Bits) (xs : List ℕ) (j : ℕ)
    (y : Store 32 a) : Prop where
  fixed : Preserved x y
  count : y.regs 2 = wordOfNat a j
  addr : y.regs 3 = wordOfNat a (j*a)
  dest : y.regs 4 = wordOfNat a (base+j)
  written : ∀ i, ∀ h : i < xs.length, j ≤ i → y.memory (base+i) = xs[i]
  untouched : ∀ i, i < base ∨ base+xs.length ≤ i → y.memory i = Initialization.startMem D i

structure Fits (a base : ℕ) (D : Bits) (xs : List ℕ) : Prop extends Source a D xs where
  short : D.length ≤ base
  bound : base + xs.length < 2 ^ a

variable {x y : Store 32 a} {base j : ℕ} {D : Bits} {xs : List ℕ}

theorem advance (hf : Fits a base D xs) (hc : Constants x) (hj : j < xs.length)
    (h : Range x base D xs (j+1) y) :
    ∃ z, transfer.Computes y (6*a+6) z ∧ Range x base D xs j z := by
  have ha := (Nat.mul_le_mul_right a hj).trans hf.length
  rw [Nat.succ_mul] at ha
  have hd := hf.short
  have hb := hf.bound
  have hk : Constants y := ⟨(h.fixed _ (by decide)).trans hc.neg,
    (h.fixed _ (by decide)).trans hc.size,(h.fixed _ (by decide)).trans hc.zero⟩
  let bs := (D.drop (j*a)).take a
  have hlen : bs.length = a := by
    simp only [bs,List.length_take,List.length_drop]
    omega
  have hm : ∀ i, ∀ hi : i < bs.length, y.memory (j*a+i) = bs[i].toNat := by
    intro i hi
    rw [h.untouched _ (.inl (by omega))]
    exact input_bit D (j*a) a i hi
  obtain ⟨w,hw,hw'⟩ := read_one hk
    (by rw [h.addr,Nat.succ_mul] : y.regs 3 = wordOfNat a (j*a+a))
    (by omega) hlen hm
  have hk' : encode bs < 2 ^ a := hlen ▸ Packet.encode_lt bs
  obtain ⟨z,hz,hz'⟩ := store_one hw' hk.neg h.count
    (by rw [h.dest,Nat.add_assoc] : y.regs 4 = wordOfNat a (base+j+1))
    (by omega) hk'
  refine ⟨z,hw.thenCompute hz,fun i hi ↦ (hz'.fixed i hi).trans (h.fixed i hi),
    hz'.count,hz'.addr,hz'.dest,?_,?_⟩
  · intro i hi he
    rcases he.eq_or_lt with he|he
    · subst i
      exact hz'.saved.trans (hf.atWord j hj)
    · rw [hz'.other _ (by omega)]
      exact h.written i hi he
  · intro i hi
    rw [hz'.other i (by omega)]
    exact h.untouched _ hi

end Loader

end SuperlinearMcsp.WordBlock
