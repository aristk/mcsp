/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockLoop

/-!
# Finite control with accepting path count evaluated in the parity field
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace Block

variable {B C : Block r} {x y : Store r a} {ys : List (Store r a)} {i : Fin r}
variable {v : ZMod 2}

def Weight (B : Block r) (x : Store r a) (n : ℕ) (v : ZMod 2) :=
  ∃ zs, B.Runs x n zs ∧ (zs.length : ZMod 2) = v

theorem Weight.mono (h : B.Weight x n v) (hm : n ≤ m) : B.Weight x m v := by
  obtain ⟨zs,hh,hz⟩ := h
  exact ⟨zs,hh.mono hm,hz⟩

theorem Computes.weight (h : C.Computes x n y) (hk : B.Weight y m v) :
    (C.thenDo B).Weight x (n+m) v := by
  obtain ⟨zs,hh,hz⟩ := hk
  exact ⟨zs,h.thenRun hh,hz⟩

theorem weight_stop (B : Block r) (hz : x.regs i = 0) : (repeatWhile i B).Weight x 1 1 :=
  ⟨[x],stop B hz,by simp⟩

theorem weight_again (hi : x.regs i ≠ 0) (h : B.Computes x n y)
    (hk : (repeatWhile i B).Weight y m v) :
    (repeatWhile i B).Weight x (n+m+1) v := by
  obtain ⟨zs,hh,hz⟩ := hk
  exact ⟨zs,again hi h hh,hz⟩

theorem weight_sum {X Y : Type} (xs : List X) (k : X → List Y) (f : X → ZMod 2)
    (h : ∀ x ∈ xs, ((k x).length : ZMod 2) = f x) :
    ((xs.flatMap k).length : ZMod 2) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,Nat.cast_add,h x (by simp),
      ih (fun y hy ↦ h y (by simp [hy])),List.map_cons,List.sum_cons]

theorem weight_many (hi : x.regs i ≠ 0) (h : B.Runs x n ys)
    (f : Store r a → ZMod 2) (hk : ∀ y ∈ ys, (repeatWhile i B).Weight y m (f y)) :
    (repeatWhile i B).Weight x (n+m+1) (ys.map f).sum := by
  classical
  have hh : ∀ y, ∃ zs, y ∈ ys →
      (repeatWhile i B).Runs y m zs ∧ (zs.length : ZMod 2) = f y := by
    intro y
    by_cases hy : y ∈ ys
    · obtain ⟨zs,hz⟩ := hk y hy
      exact ⟨zs,fun _ ↦ hz⟩
    exact ⟨[],fun h' ↦ (hy h').elim⟩
  choose k h' using hh
  exact ⟨_,many hi h k (fun y hy ↦ (h' y hy).1),
    weight_sum ys k f (fun y hy ↦ (h' y hy).2)⟩

end Block

end SuperlinearMcsp.WordBlock
