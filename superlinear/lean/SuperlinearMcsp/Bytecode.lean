/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.UpperMemory

/-!
# The finite program format for a word-addressed image
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace VM

open Block


inductive Op where
  | immediate
  | plus
  | shiftL
  | shiftR
  | mask
  | join
  | xor
  | load
  | peek
  | store
  | nop
  | reject
  | draw
  deriving DecidableEq

def Op.number : Op → ℕ
  | .immediate => 0
  | .plus => 1
  | .shiftL => 2
  | .shiftR => 3
  | .mask => 4
  | .join => 5
  | .xor => 6
  | .load => 7
  | .peek => 8
  | .store => 9
  | .nop => 10
  | .reject => 11
  | .draw => 12

theorem Op.number_lt (op : Op) : op.number < 13 := by cases op <;> decide

structure Action (a : ℕ) where
  op : Op
  dst : Addr a
  x : Addr a
  y : Addr a
  imm : Word a

structure Line (a : ℕ) extends Action a where
  whenZero : Word a
  whenNonzero : Word a

def Line.next (l : Line a) (s : Data a) : Word a :=
  if s l.x = 0 then l.whenZero else l.whenNonzero

def Line.words (l : Line a) : List ℕ :=
  [l.whenZero.val,l.whenNonzero.val,l.imm.val,(top l.dst).val,
    (top l.x).val,(top l.y).val,l.op.number]

@[simp] theorem Line.length (l : Line a) : l.words.length = 7 := rfl

theorem Line.fits (l : Line a) (ha : 4 ≤ a) : ∀ i ∈ l.words, i < 2 ^ a := by
  intro i hi
  simp only [Line.words,List.mem_cons,List.mem_nil_iff,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fin.isLt _
  · exact Fin.isLt _
  · exact Fin.isLt _
  · exact Fin.isLt _
  · exact Fin.isLt _
  · exact Fin.isLt _
  exact l.op.number_lt.trans_le (le_trans (by decide : 13 ≤ 2 ^ 4)
    (Nat.pow_le_pow_right (by decide) ha))

def Action.update (o : Action a) (ro s : Data a) : Data a :=
  let f := Function.update s o.dst
  let x := s o.x
  let y := s o.y
  match o.op with
  | .immediate => f o.imm
  | .plus => f (add a x y)
  | .shiftL => f (shift a .left x y)
  | .shiftR => f (shift a .right x y)
  | .mask => f (bitwise a .and x y)
  | .join => f (bitwise a .or x y)
  | .xor => f (bitwise a .xor x y)
  | .load => f (s (lower x))
  | .peek => f (ro (lower x))
  | .store => Function.update s (lower x) y
  | _ => s

/-- An instruction is in the immutable portion, entirely below the boundary
between data and work memory. Address zero is reserved for successful exit. -/
def At (ro : Data a) (pc : Word a) (l : Line a) : Prop :=
  pc ≠ 0 ∧ pc.val+7 ≤ half a ∧
    ∀ j v, l.words[j]? = some v → ro (wordOfNat (a-1) (pc.val+j)) = wordOfNat a v

end VM

end SuperlinearMcsp.WordBlock
