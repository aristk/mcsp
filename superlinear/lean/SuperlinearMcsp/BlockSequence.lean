/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WordBlock

/-!
# Sequential composition preserves both multiplicities and the elapsed time bound
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}

namespace Block

variable {A B Z N : Block r} {x y z : Store r a} {ys zs : List (Store r a)} {i : Fin r}

theorem Runs.mono (h : A.Runs x n ys) (hb : n ≤ m) : A.Runs x m ys := by
  intro c p f out hf fuel hn g hg
  exact h p f out hf fuel (hb.trans hn) g (fun y hy t ht hu ↦ hg y hy t (by omega) hu)

theorem sum_after {X Y : Type} (xs : List X) (k : X → List Y) (g : Y → ℕ) :
    ((xs.flatMap k).map g).sum = (xs.map (fun x ↦ ((k x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons,ih]

theorem Runs.bind (h : A.Runs x n ys) (k : Store r a → List (Store r a))
    (hk : ∀ y ∈ ys, B.Runs y m (k y)) :
    (A.thenDo B).Runs x (n+m) (ys.flatMap k) := by
  intro c p f out hf fuel hn g hg
  have ha : A.Installed p (f ∘ Sum.inl) (f (.inr B.first)) := fun i ↦ hf (.inl i)
  have hb : B.Installed p (f ∘ Sum.inr) out := fun i ↦ hf (.inr i)
  rw [sum_after]
  refine h p _ _ ha fuel (by omega) _ ?_
  intro y hy t ht hu
  refine hk y hy p _ _ hb t (by omega) g ?_
  intro z hz t' ht' hu'
  exact hg z (List.mem_flatMap.mpr ⟨y,hy,hz⟩) t' (by omega) (by omega)

theorem Computes.thenRun (h : A.Computes x n y) (k : B.Runs y m zs) :
    (A.thenDo B).Runs x (n+m) zs := by
  have hk : ∀ u ∈ [y], B.Runs u m zs := by
    intro u hu
    rw [List.mem_singleton] at hu
    exact hu.symm ▸ k
  simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using h.bind (B := B) (fun _ ↦ zs) hk

theorem Computes.thenCompute (h : A.Computes x n y) (k : B.Computes y m z) :
    (A.thenDo B).Computes x (n+m) z := h.thenRun k

theorem Runs.none (h : A.Runs x n []) (B : Block r) : (A.thenDo B).Runs x n [] := by
  exact h.bind (m := 0) (B := B) (fun _ ↦ []) (by simp)

end Block

end SuperlinearMcsp.WordBlock
