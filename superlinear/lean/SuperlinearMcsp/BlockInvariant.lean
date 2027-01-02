/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockBranch
import SuperlinearMcsp.BlockSequence
import SuperlinearMcsp.BlockPrimitives

/-!
# Countdown loops and arithmetic on the actual finite registers
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}

namespace Block

variable {A B Z N : Block r} {x y z : Store r a} {ys zs : List (Store r a)} {i : Fin r}

theorem loop (P : ℕ → Store r a → Prop) (n k : ℕ)
    (h : P n x) (hz : ∀ y, P 0 y → y.regs i = 0)
    (hs : ∀ j < n, ∀ y, P (j+1) y → y.regs i ≠ 0 ∧
      ∃ z, B.Computes y k z ∧ P j z) :
    ∃ z, (repeatWhile i B).Computes x (n*(k+1)+1) z ∧ P 0 z := by
  induction n generalizing x with
  | zero =>
    rw [zero_mul]
    exact ⟨x,stop B (hz x h),h⟩
  | succ n ih =>
    obtain ⟨hn,y,hy,hy'⟩ := hs n (by omega) x h
    obtain ⟨z,hz',hp⟩ := ih hy' (fun j hj ↦ hs j (by omega))
    exact ⟨z,(again hn hy hz').mono (by rw [Nat.succ_mul]; omega),hp⟩

end Block

theorem word_val {n a : ℕ} (h : n < 2 ^ a) : (wordOfNat a n).val = n :=
  Nat.mod_eq_of_lt h

theorem word_nz (h : n + 1 < 2 ^ a) : wordOfNat a (n+1) ≠ 0 := by
  intro he
  have hh := congrArg Fin.val he
  rw [word_val h] at hh
  change n+1 = 0 at hh
  omega

@[simp] theorem word_zero (a : ℕ) : wordOfNat a 0 = 0 := by
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.two_pow_pos a))

theorem word_equal (x : Word a) : wordOfNat a x.val = x := Fin.ext (word_val x.isLt)

@[simp] theorem word_add (a i j : ℕ) :
    add a (wordOfNat a i) (wordOfNat a j) = wordOfNat a (i+j) := by
  apply Fin.ext
  exact (Nat.add_mod i j (2^a)).symm

def decrement (a : ℕ) := wordOfNat a (2^a-1)

@[simp] theorem word_dec (a n : ℕ) :
    add a (wordOfNat a (n+1)) (decrement a) = wordOfNat a n := by
  rw [decrement,word_add,show n+1+(2^a-1) = n+2^a by have := Nat.two_pow_pos a; omega]
  exact Fin.ext (Nat.add_mod_right n (2^a))

@[simp] theorem put_eq (x : Store r a) (i : Fin r) (v : Word a) : (x.put i v).regs i = v :=
  Function.update_self _ _ _

@[simp] theorem put_ne (x : Store r a) {i j : Fin r} (v : Word a) (h : j ≠ i) :
    (x.put i v).regs j = x.regs j := Function.update_of_ne h _ _

@[simp] theorem put_mem (x : Store r a) (i : Fin r) (v : Word a) :
    (x.put i v).memory = x.memory := rfl

end SuperlinearMcsp.WordBlock
