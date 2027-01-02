/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockInvariant

/-!
# Two disjoint banks of physical memory for the word interpreter
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace VM

open Block


abbrev Addr (a : ℕ) := Word (a-1)
abbrev Data (a : ℕ) := Addr a → Word a

def half (a : ℕ) := 2^(a-1)

def lower (w : Word a) : Addr a := wordOfNat (a-1) w.val

def top (i : Addr a) : Word a := wordOfNat a (half a + i.val)

def bottom (i : Addr a) : Word a := wordOfNat a i.val

theorem half_eq (ha : 1 ≤ a) : half a + half a = 2^a := by
  rw [← Nat.mul_two,half,← pow_succ,Nat.sub_add_cancel ha]

theorem half_lt (ha : 1 ≤ a) : half a < 2^a := by
  have hh := half_eq ha
  have hp : 0 < half a := Nat.two_pow_pos _
  omega

theorem addr_lt (i : Addr a) : i.val < half a := i.isLt

theorem top_val (ha : 1 ≤ a) (i : Addr a) : (top (a := a) i).val = half a + i.val := by
  apply word_val
  have := addr_lt (a := a) i
  have := half_eq ha
  omega

theorem bottom_val (ha : 1 ≤ a) (i : Addr a) : (bottom (a := a) i).val = i.val :=
  word_val ((addr_lt (a := a) i).trans (half_lt ha))

theorem mask_word (ha : 1 ≤ a) (x : Word a) :
    bitwise a .and x (wordOfNat a (half a - 1)) = bottom (lower x) := by
  change wordOfNat a (x.val &&& (wordOfNat a (half a - 1)).val) = _
  rw [word_val (by have := half_lt ha; omega : half a-1 < 2^a),half,
    Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem mask_top (ha : 1 ≤ a) (x : Word a) :
    add a (bitwise a .and x (wordOfNat a (half a - 1))) (wordOfNat a (half a)) =
      top (lower x) := by
  rw [mask_word ha,bottom,word_add,Nat.add_comm,top]

structure Banks (ro s : Data a) (x : Store 32 a) : Prop where
  lowerBank : ∀ i : Addr a, wordOfNat a (x.memory i.val) = ro i
  upperBank : ∀ i : Addr a, wordOfNat a (x.memory (half a+i.val)) = s i

variable {ro s : Data a} {x : Store 32 a}

theorem Banks.put (h : Banks ro s x) (i : Fin 32) (v : Word a) :
    Banks ro s (x.put i v) := ⟨h.lowerBank,h.upperBank⟩

theorem Banks.save (h : Banks ro s x) (ha : 1 ≤ a) {d e : Fin 32} {i : Addr a}
    (hi : x.regs d = top i) :
    Banks ro (Function.update s i (x.regs e)) (x.save d e) := by
  constructor
  · intro j
    have hu : j.val ≠ half a + i.val := by have := addr_lt (a := a) j; omega
    rw [Store.save,hi]
    simp only [top_val ha,ite_eq_right hu,h.lowerBank]
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [Store.save,hi,top_val ha,ite_true,word_equal,Function.update_self]
    have hu : half a + j.val ≠ half a + i.val := by
      exact fun he ↦ hj (Fin.ext (Nat.add_left_cancel he))
    simp only [Store.save,hi,top_val ha,ite_eq_right hu,Function.update_of_ne hj,h.upperBank]

end VM

end SuperlinearMcsp.WordBlock
