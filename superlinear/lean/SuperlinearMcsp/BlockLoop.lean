/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockSequence
import SuperlinearMcsp.BlockBranch

/-!
# Iteration with a nonuniform remaining running time and an explicit multiset of exits
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}

namespace Block

variable {A B Z N : Block r} {x y z : Store r a} {ys zs : List (Store r a)} {i : Fin r}

theorem many (hz : x.regs i ≠ 0) (h : B.Runs x n ys)
    (k : Store r a → List (Store r a))
    (hk : ∀ y ∈ ys, (repeatWhile i B).Runs y m (k y)) :
    (repeatWhile i B).Runs x (n+m+1) (ys.flatMap k) := by
  intro c p f out hf fuel hn g hg
  cases fuel with
  | zero => omega
  | succ u =>
    let next := f (repeatWhile i B).first
    have he : p.instruction (f (repeatWhile i B).first) =
        .branchZero i out (f (.inr B.first)) := hf (.inl ())
    rw [branch_step _ _ _ _ _ he,ite_eq_right hz,sum_after]
    have hb : B.Installed p (f ∘ Sum.inr) next := fun j ↦ hf (.inr j)
    refine h p _ _ hb u (by omega) _ ?_
    intro y hy t ht hu
    refine hk y hy p f out hf t (by omega) g ?_
    intro z h' t' hl hq
    exact hg z (List.mem_flatMap.mpr ⟨y,hy,h'⟩) t' (by omega) (by omega)

theorem countdown (x : ℕ → Store r a) (n k : ℕ)
    (hz : (x 0).regs i = 0) (hn : ∀ j < n, (x (j+1)).regs i ≠ 0)
    (h : ∀ j < n, B.Computes (x (j+1)) k (x j)) :
    (repeatWhile i B).Computes (x n) (n * (k+1) + 1) (x 0) := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact stop B hz
  | succ n ih =>
    have step := again (hn n (by omega)) (h n (by omega))
      (ih (fun j hj ↦ hn j (by omega)) (fun j hj ↦ h j (by omega)))
    exact step.mono (by rw [Nat.succ_mul]; omega)

theorem forward (x : ℕ → Store r a) (n k : ℕ)
    (hz : (x n).regs i = 0) (hn : ∀ j < n, (x j).regs i ≠ 0)
    (h : ∀ j < n, B.Computes (x j) k (x (j+1))) :
    (repeatWhile i B).Computes (x 0) (n * (k+1) + 1) (x n) := by
  have hc := countdown (B := B) (i := i) (fun j ↦ x (n-j)) n k
  rw [Nat.sub_self] at hc
  apply hc hz
  · intro j hj
    exact hn _ (by omega)
  · intro j hj
    rw [show n-j = n-(j+1)+1 by omega]
    exact h _ (by omega)

end Block

end SuperlinearMcsp.WordBlock
