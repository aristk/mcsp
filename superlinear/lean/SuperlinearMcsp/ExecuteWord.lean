/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ReadOperands

/-!
# Arithmetic and indirect word accesses in the bytecode interpreter
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace VM

open Block


variable {x y : Store 32 a} {ro s : Data a} {l : Line a} {pc : Word a}

theorem StateAt.temp (h : StateAt ro s pc x) (v : Word a) : StateAt ro s pc (x.put 16 v) := by
  refine ⟨h.toBanks.put _ _,⟨?_,?_,?_,?_⟩,?_⟩ <;>
    simp (disch := decide) only [put_ne,h.dec,h.one,h.base,h.mask,h.cursor]

theorem StateAt.save (h : StateAt ro s pc x) (ha : 1 ≤ a)
    {d e : Fin 32} {i : Addr a} {v : Word a} (hi : x.regs d = top i)
    (hv : x.regs e = v) :
    StateAt ro (Function.update s i v) pc (x.save d e) := by
  subst v
  exact ⟨h.toBanks.save ha hi,⟨h.dec,h.one,h.base,h.mask⟩,h.cursor⟩

def computeValue (k : ℕ) : Block 32 :=
  match k with
  | 0 => copyReg 16 13
  | 1 => plus 16 6 7
  | 2 => sh 16 6 7 .left
  | 3 => sh 16 6 7 .right
  | 4 => bitOp 16 6 7 .and
  | 5 => bitOp 16 6 7 .or
  | 6 => bitOp 16 6 7 .xor
  | 7 => ((bitOp 16 6 12 .and).thenDo (plus 16 16 11)).thenDo (fetch 16 16)
  | _ => (bitOp 16 6 12 .and).thenDo (fetch 16 16)

def value (o : Action a) (ro s : Data a) : Word a :=
  let x := s o.x
  let y := s o.y
  match o.op with
  | .immediate => o.imm
  | .plus => add a x y
  | .shiftL => shift a .left x y
  | .shiftR => shift a .right x y
  | .mask => bitwise a .and x y
  | .join => bitwise a .or x y
  | .xor => bitwise a .xor x y
  | .load => s (lower x)
  | _ => ro (lower x)

def pointer : Block 32 := (bitOp 16 6 12 .and).thenDo (plus 16 16 11)

theorem pointer_eq (ha : 1 ≤ a) (h : Args ro s l x) :
    pointer.Computes x 2 ((x.put 16 (bottom (lower (s l.x)))).put 16 (top (lower (s l.x)))) := by
  have hh := (bitOp_eq 16 6 12 x .and).thenCompute (plus_eq 16 16 11 _)
  rw [h.first,h.mask,put_eq,put_ne _ _ (by decide),h.base,mask_top ha,mask_word ha] at hh
  exact hh

theorem load_eq (ha : 1 ≤ a) (h : Args ro s l x) :
    ∃ z, (computeValue 7).Computes x 3 z ∧ StateAt ro s (l.next s) z ∧
      z.regs 16 = s (lower (s l.x)) ∧ z.regs 5 = top l.dst := by
  have hh := (pointer_eq ha h).thenCompute (fetch_eq 16 16 _)
  rw [put_eq,put_mem,put_mem,top_val ha,h.upperBank] at hh
  refine ⟨_,hh,((h.toStateAt.temp _).temp _).temp _,put_eq ..,?_⟩
  simp (disch := decide) only [put_ne,h.dst]

theorem peek_eq (ha : 1 ≤ a) (h : Args ro s l x) :
    ∃ z, (computeValue 8).Computes x 3 z ∧ StateAt ro s (l.next s) z ∧
      z.regs 16 = ro (lower (s l.x)) ∧ z.regs 5 = top l.dst := by
  have hh := (bitOp_eq 16 6 12 x .and).thenCompute (fetch_eq 16 16 _)
  rw [h.first,h.mask,mask_word ha,put_eq,put_mem,bottom_val ha,h.lowerBank] at hh
  refine ⟨_,hh.mono (by decide : 1+1 ≤ 3),(h.toStateAt.temp _).temp _,put_eq ..,?_⟩
  simp (disch := decide) only [put_ne,h.dst]

end VM

end SuperlinearMcsp.WordBlock
