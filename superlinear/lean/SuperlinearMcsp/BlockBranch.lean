/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WordBlock

/-!
# Branching and exact loop costs for the register machine
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}

namespace Block

variable {A B Z N : Block r} {x y z : Store r a} {ys zs : List (Store r a)} {i : Fin r}

theorem branch_step (p : Program r c a) (pc z q : PC c) (x : Store r a)
    (h : p.instruction pc = .branchZero i z q) (fuel : ℕ) :
    paths p pc x (fuel+1) = paths p (if x.regs i = 0 then z else q) x fuel := by
  simp only [paths,evalPaths,h]
  rfl

theorem on_zero (N : Block r) (hz : x.regs i = 0) (h : Z.Runs x n ys) :
    (branch i Z N).Runs x (n+1) ys := by
  intro c p f out hf fuel hn g hg
  cases fuel with
  | zero => omega
  | succ u =>
    let fz (j : Z.Label) := f (.inr (.inl j))
    let fn (j : N.Label) := f (.inr (.inr j))
    have hj : Z.Installed p fz out := fun j ↦ hf (.inr (.inl j))
    have he : p.instruction (f (branch i Z N).first) = .branchZero i (fz Z.first) (fn N.first) :=
      hf (.inl ())
    rw [branch_step _ _ _ _ _ he,ite_eq_left hz]
    exact h p _ _ hj u (by omega) g (fun y hy t ht hu ↦ hg y hy t (by omega) (by omega))

theorem on_nonzero (Z : Block r) (hz : x.regs i ≠ 0) (h : N.Runs x n ys) :
    (branch i Z N).Runs x (n+1) ys := by
  intro c p f out hf fuel hn g hg
  cases fuel with
  | zero => omega
  | succ u =>
    let fz (j : Z.Label) := f (.inr (.inl j))
    let fn (j : N.Label) := f (.inr (.inr j))
    have hj : N.Installed p fn out := fun j ↦ hf (.inr (.inr j))
    have he : p.instruction (f (branch i Z N).first) = .branchZero i (fz Z.first) (fn N.first) :=
      hf (.inl ())
    rw [branch_step _ _ _ _ _ he,ite_eq_right hz]
    exact h p _ _ hj u (by omega) g (fun y hy t ht hu ↦ hg y hy t (by omega) (by omega))

theorem stop (B : Block r) (hz : x.regs i = 0) : (repeatWhile i B).Computes x 1 x := by
  intro c p f out hf fuel hn g hg
  cases fuel with
  | zero => omega
  | succ u =>
    have he : p.instruction (f (repeatWhile i B).first) =
        .branchZero i out (f (.inr B.first)) := hf (.inl ())
    rw [branch_step _ _ _ _ _ he,ite_eq_left hz]
    simpa using hg x (by simp) u (by omega) (by omega)

theorem again (hz : x.regs i ≠ 0) (h : B.Computes x n y) (k : (repeatWhile i B).Runs y m zs) :
    (repeatWhile i B).Runs x (n+m+1) zs := by
  intro c p f out hf fuel hn g hg
  cases fuel with
  | zero => omega
  | succ u =>
    let next := f (repeatWhile i B).first
    have he : p.instruction (f (repeatWhile i B).first) =
        .branchZero i out (f (.inr B.first)) := hf (.inl ())
    rw [branch_step _ _ _ _ _ he,ite_eq_right hz]
    have hb : B.Installed p (f ∘ Sum.inr) next := fun j ↦ hf (.inr j)
    have h' := h p _ _ hb u (by omega) (fun _ ↦ (zs.map g).sum)
    simp only [List.mem_singleton,forall_eq,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero] at h'
    apply h'
    intro t ht hu
    exact k p f out hf t (by omega) g (fun z hz t' hl hq ↦ hg z hz t' (by omega) (by omega))

end Block

end SuperlinearMcsp.WordBlock
