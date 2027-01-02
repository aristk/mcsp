/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMEffect

/-!
# Exact natural values of VM expressions and a countdown step
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Expr

open ProgramISA
open scoped Classical

variable {a i n m : ℕ} {ro s : Data a} {x y : Expr}

def Gives (ro s : Data a) (e : Expr) (n : ℕ) := (eval ro s e).val = n

theorem Gives.lt (h : Gives ro s x n) : n < 2 ^ a := h ▸ (eval ro s x).isLt

theorem Gives.word (h : Gives ro s x n) : eval ro s x = wordOfNat a n := by
  rw [← show _ = n from h,word_equal]

theorem Gives.any (ro s : Data a) (x : Expr) : Gives ro s x (eval ro s x).val := rfl

theorem Gives.constant (ro s : Data a) (hn : n < 2^a) : Gives ro s (.const n) n :=
  word_val hn

theorem Gives.add (h : Gives ro s x n) (g : Gives ro s y m) (hf : n+m < 2^a) :
    Gives ro s (.bin .plus x y) (n+m) := by
  unfold Gives at *
  simp only [eval,Binary.eval,ProgramISA.add,h,g,word_val hf]

theorem Gives.shl (h : Gives ro s x n) (g : Gives ro s y m) (hf : n <<< m < 2^a) :
    Gives ro s (.bin .left x y) (n <<< m) := by
  unfold Gives at *
  rw [Nat.shiftLeft_eq] at hf ⊢
  simp only [eval,Binary.eval,shift,h,g,word_val hf]

theorem Gives.shr (h : Gives ro s x n) (g : Gives ro s y m) :
    Gives ro s (.bin .right x y) (n >>> m) := by
  have hf := (Nat.shiftRight_le n m).trans_lt h.lt
  unfold Gives at *
  rw [Nat.shiftRight_eq_div_pow] at hf ⊢
  simp only [eval,Binary.eval,shift,h,g,word_val hf]

theorem Gives.mask (h : Gives ro s x n) (g : Gives ro s y m) :
    Gives ro s (.bin .mask x y) (n &&& m) := by
  have hf : n &&& m < 2^a := Nat.and_le_left.trans_lt h.lt
  unfold Gives at *
  simp only [eval,Binary.eval,bitwise,h,g,word_val hf]

theorem Gives.join (h : Gives ro s x n) (g : Gives ro s y m) :
    Gives ro s (.bin .join x y) (n ||| m) := by
  have hf := Nat.or_lt_two_pow h.lt g.lt
  unfold Gives at *
  simp only [eval,Binary.eval,bitwise,h,g,word_val hf]

theorem Gives.exclusive (h : Gives ro s x n) (g : Gives ro s y m) :
    Gives ro s (.bin .xor x y) (n ^^^ m) := by
  have hf := Nat.xor_lt_two_pow h.lt g.lt
  unfold Gives at *
  simp only [eval,Binary.eval,bitwise,h,g,word_val hf]

theorem Gives.load (h : Gives ro s x n) (hs : (s (localAddr a n)).val = m) :
    Gives ro s (.read x) m := by
  unfold Gives at *
  rw [eval,h,hs]

theorem Gives.localWord (h : Gives ro s x n) (hn : n < localSize a)
    (hs : s (wordOfNat (a-1) n) = wordOfNat a m) (hm : m < 2^a) :
    Gives ro s (.read x) m := by
  apply h.load
  rw [localAddr_eq hn,hs,word_val hm]

theorem Gives.input (h : Gives ro s x n)
    (hs : ro (wordOfNat (a-1) n) = wordOfNat a m) (hm : m < 2^a) :
    Gives ro s (.peek x) m := by
  unfold Gives at *
  rw [eval,lower,h,hs,word_val hm]

theorem Gives.zero (h : Gives ro s x 0) : eval ro s x = 0 := Fin.ext h

theorem Gives.ne (h : Gives ro s x n) (hn : n ≠ 0) : eval ro s x ≠ 0 := by
  intro he
  unfold Gives at h
  rw [he] at h
  exact hn h.symm

def dec (a : ℕ) (e : Expr) := bin .plus e (.const (2^a - 1))

theorem Gives.pred (h : Gives ro s x (n+1)) : Gives ro s (dec a x) n := by
  have hh := h.lt
  unfold Gives at *
  simp only [dec,eval,Binary.eval,ProgramISA.add,h,word_val (by omega : 2^a-1 < 2^a)]
  rw [show n+1+(2^a-1) = n+2^a by omega]
  change (n+2^a) % 2^a = n
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def cell (i : ℕ) := read (const i)

def set (s : Data a) (i n : ℕ) := Function.update s (wordOfNat (a-1) i) (wordOfNat a n)

theorem at_cell (ro s : Data a) (hi : i < localSize a) :
    Gives ro s (cell i) (s (wordOfNat (a-1) i)).val :=
  (Gives.constant ro s (hi.trans_le (localSize_le_word _))).load (by rw [localAddr_eq hi])

theorem set_self (s : Data a) (i : ℕ) (hn : n < 2 ^ a) :
    (set s i n (wordOfNat (a-1) i)).val = n := by
  rw [set,Function.update_self,word_val hn]

theorem set_other (s : Data a) (n : ℕ) (hi : i < localSize a) (hm : m < localSize a)
    (h : m ≠ i) : set s i n (wordOfNat (a-1) m) = s (wordOfNat (a-1) m) := by
  apply Function.update_of_ne
  intro he
  have hx := congrArg Fin.val he
  rw [word_val (hm.trans_le (localSize_le _)),word_val (hi.trans_le (localSize_le _))] at hx
  exact h hx

theorem assign_set (hi : i < localSize a) (h : Gives ro s x n) :
    assign ro s (.const i) x = set s i n := by
  rw [assign,eval,word_val (hi.trans_le (localSize_le_word _)),localAddr_eq hi,h.word]
  rfl

theorem write (hi : i < localSize a) (h : Gives ro s x n)
    (hf : localSize a + assignDepth (.const i) x ≤ half a) :
    Effect (assignCode a (.const i) x) ro s (1+x.cost+3) (set s i n) 1 := by
  rw [← assign_set hi h]
  exact Effect.write _ _ _ _ hf

end SuperlinearMcsp.WordBlock.VM.Expr
