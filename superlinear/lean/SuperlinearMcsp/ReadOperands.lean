/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ReadLine

/-!
# Dereferencing both sources and choosing the continuation
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace VM

open Block


def selectPC : Block 32 := single (fun out ↦ .selectZero 2 6 14 15 out)

theorem select_pc (x : Store 32 a) :
    selectPC.Computes x 1 (x.put 2 (if x.regs 6 = 0 then x.regs 14 else x.regs 15)) := by
  apply one x (fun out ↦ .selectZero 2 6 14 15 out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

structure Args (ro s : Data a) (l : Line a) (x : Store 32 a) : Prop
    extends StateAt ro s (l.next s) x where
  imm : x.regs 13 = l.imm
  dst : x.regs 5 = top l.dst
  first : x.regs 6 = s l.x
  second : x.regs 7 = s l.y

def operands : Block 32 := ((fetch 6 6).thenDo (fetch 7 7)).thenDo selectPC

variable {x y : Store 32 a} {ro s : Data a} {l : Line a} {pc : Word a}

theorem Args.same (h : Args ro s l x) (h' : Same x y) : Args ro s l y := by
  have hb : Banks ro s y := ⟨fun i ↦ by rw [h'.mem,h.lowerBank],
    fun i ↦ by rw [h'.mem,h.upperBank]⟩
  have hc : Controls y := ⟨(h'.fixed _ (by decide)).trans h.dec,
    (h'.fixed _ (by decide)).trans h.one,(h'.fixed _ (by decide)).trans h.base,
    (h'.fixed _ (by decide)).trans h.mask⟩
  exact ⟨⟨hb,hc,(h'.fixed _ (by decide)).trans h.cursor⟩,
    (h'.fixed _ (by decide)).trans h.imm,(h'.fixed _ (by decide)).trans h.dst,
    (h'.fixed _ (by decide)).trans h.first,(h'.fixed _ (by decide)).trans h.second⟩

theorem read_operands (ha : 1 ≤ a) (h : Raw ro s l x) :
    ∃ y, operands.Computes x 3 y ∧ Args ro s l y ∧ y.regs 3 = wordOfNat a l.op.number := by
  have h₆ : wordOfNat a (x.memory (x.regs 6).val) = s l.x := by
    rw [h.first,top_val ha,h.upperBank]
  have h₇ : wordOfNat a (x.memory (x.regs 7).val) = s l.y := by
    rw [h.second,top_val ha,h.upperBank]
  have ht := ((fetch_eq 6 6 x).thenCompute (fetch_eq 7 7 _)).thenCompute (select_pc _)
  simp (disch := decide) only [h₆,put_ne,put_mem,put_eq,h₇,h.zero,h.nonzero] at ht
  let y := ((x.put 6 (s l.x)).put 7 (s l.y)).put 2 (l.next s)
  have hc : Controls y := by
    constructor <;> simp (disch := decide) only [y,put_ne,h.dec,h.one,h.base,h.mask]
  have hb : Banks ro s y := ⟨h.lowerBank,h.upperBank⟩
  refine ⟨y,ht,⟨⟨hb,hc,put_eq _ _ _⟩,?_,?_,?_,?_⟩,?_⟩ <;>
    simp (disch := decide) only [y,put_ne,put_eq,h.imm,h.dst,h.operation]

def prelude : Block 32 := (fetchSeq slots).thenDo operands

theorem prepare (ha : 1 ≤ a) (h : StateAt ro s pc x) (hi : At ro pc l) :
    ∃ y, prelude.Computes x 18 y ∧ Args ro s l y ∧ y.regs 3 = wordOfNat a l.op.number := by
  obtain ⟨y,hy,hy'⟩ := read_line ha h hi
  obtain ⟨z,hz,hz'⟩ := read_operands ha hy'
  exact ⟨z,hy.thenCompute hz,hz'⟩

end VM

end SuperlinearMcsp.WordBlock
