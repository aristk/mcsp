/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WordBlock

/-!
# Single word operations take one tick and have no unintended branches
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}

def Store.put (x : Store r a) (i : Fin r) (v : Word a) : Store r a :=
  ⟨Function.update x.regs i v,x.memory⟩

def Store.save (x : Store r a) (i j : Fin r) : Store r a :=
  ⟨x.regs,fun u ↦ if u = (x.regs i).val then (x.regs j).val else x.memory u⟩

namespace Block

variable (i j h : Fin r) (x : Store r a)

def copyReg : Block r := single (fun out ↦ .move i j out)
def bitOp (b : BitOp) : Block r := single (fun out ↦ .bitwise b i j h out)
def inv : Block r := single (fun out ↦ .complement i j out)
def plus : Block r := single (fun out ↦ .add i j h out)
def minus : Block r := single (fun out ↦ .sub i j h out)
def sh (b : ShiftDir) : Block r := single (fun out ↦ .shift b i j h out)
def fetch : Block r := single (fun out ↦ .load i j out)
def save : Block r := single (fun out ↦ .store i j out)

theorem one (op : ∀ {c a : ℕ}, PC c → Instruction r c a) (y : Store r a)
    (step : ∀ {c} (p : Program r c a) (pc out : PC c), p.instruction pc = op out →
      ∀ t, paths p pc x (t+1) = paths p out y t) :
    (single op).Computes x 1 y := by
  intro c p f out hf fuel hn g hg
  cases fuel with
  | zero => omega
  | succ t =>
    rw [step p _ out (hf (single op).first)]
    simpa using hg y (by simp) t (by omega) (by omega)

theorem skip_eq : skip.Computes x 1 x := by
  apply one x (fun out ↦ .jump out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

theorem reject_eq : reject.Runs x 1 [] := by
  intro c p f out hf fuel hn g hg
  have he : p.instruction (f reject.first) = .halt false := hf ()
  cases fuel with
  | zero => omega
  | succ t =>
    rw [paths,evalPaths,he]
    rfl

theorem draw_eq : (draw i).Runs x 1
    ((List.range (2^a)).map (fun v ↦ x.put i (wordOfNat a v))) := by
  intro c p f out hf fuel hn g hg
  have he : p.instruction (f (draw i).first) = .guess i out := hf ()
  cases fuel with
  | zero => omega
  | succ t =>
    rw [paths,evalPaths,he,List.map_map]
    apply congrArg List.sum
    refine List.map_congr_left ?_
    intro v hv
    exact hg _ (List.mem_map.mpr ⟨v,hv,rfl⟩) t (by omega) (by omega)

theorem copyReg_eq : (copyReg i j).Computes x 1
    (x.put i (x.regs j)) := by
  apply one x (fun out ↦ .move i j out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

theorem bitOp_eq (b : BitOp) : (bitOp i j h b).Computes x 1
    (x.put i (bitwise a b (x.regs j) (x.regs h))) := by
  apply one x (fun out ↦ .bitwise b i j h out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

theorem inv_eq : (inv i j).Computes x 1
    (x.put i (complement a (x.regs j))) := by
  apply one x (fun out ↦ .complement i j out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

theorem plus_eq : (plus i j h).Computes x 1
    (x.put i (add a (x.regs j) (x.regs h))) := by
  apply one x (fun out ↦ .add i j h out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

theorem minus_eq : (minus i j h).Computes x 1
    (x.put i (sub a (x.regs j) (x.regs h))) := by
  apply one x (fun out ↦ .sub i j h out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

theorem sh_eq (b : ShiftDir) : (sh i j h b).Computes x 1
    (x.put i (shift a b (x.regs j) (x.regs h))) := by
  apply one x (fun out ↦ .shift b i j h out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

theorem fetch_eq : (fetch i j).Computes x 1
    (x.put i (wordOfNat a (x.memory (x.regs j).val))) := by
  apply one x (fun out ↦ .load i j out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

theorem save_eq : (save i j).Computes x 1
    (x.save i j) := by
  apply one x (fun out ↦ .store i j out)
  intro c p pc out he t
  rw [paths,evalPaths,he]
  rfl

end Block

end SuperlinearMcsp.WordBlock
