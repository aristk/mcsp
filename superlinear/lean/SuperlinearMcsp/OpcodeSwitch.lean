/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockInvariant

/-!
# Dispatch on a bounded instruction tag with a uniform time bound
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace VM

open Block


def dispatch : ℕ → (ℕ → Block 32) → Block 32
  | 0, _ => reject
  | n+1, f => branch 3 (f 0) ((plus 3 3 0).thenDo (dispatch n (fun i ↦ f (i+1))))

structure Same (x y : Store 32 a) : Prop where
  fixed : ∀ i, i ≠ 3 → y.regs i = x.regs i
  mem : y.memory = x.memory

theorem Same.refl (x : Store 32 a) : Same x x := ⟨fun _ _ ↦ rfl,rfl⟩

theorem Same.trans {x y z : Store 32 a} (h : Same x y) (k : Same y z) : Same x z :=
  ⟨fun i hi ↦ (k.fixed i hi).trans (h.fixed i hi),k.mem.trans h.mem⟩

variable {x : Store 32 a} {i : ℕ} {f : ℕ → Block 32}

theorem dispatch_runs (hi : i < n) (ha : i < 2 ^ a)
    (hd : x.regs 0 = decrement a) (hv : x.regs 3 = wordOfNat a i)
    (P : List (Store 32 a) → Prop)
    (hk : ∀ y, Same x y → ∃ ys, (f i).Runs y m ys ∧ P ys) :
    ∃ ys, (dispatch n f).Runs x (m + 2*n) ys ∧ P ys := by
  induction n generalizing f i x with
  | zero => omega
  | succ n ih =>
    rw [dispatch]
    cases i with
    | zero =>
      obtain ⟨ys,hy,hp⟩ := hk x (Same.refl _)
      exact ⟨ys,(on_zero _ (hv.trans (word_zero a)) hy).mono (by omega),hp⟩
    | succ i =>
      let y := x.put 3 (add a (x.regs 3) (x.regs 0))
      have hs : Same x y := ⟨fun j hj ↦ put_ne _ _ hj,rfl⟩
      have hy : y.regs 3 = wordOfNat a i := by
        rw [show y.regs 3 = _ from put_eq x 3 _,hv,hd,word_dec]
      obtain ⟨zs,hz,hp⟩ := ih (f := fun j ↦ f (j+1)) (i := i) (x := y)
        (by omega) (by omega) ((hs.fixed _ (by decide)).trans hd) hy
        (fun z hz ↦ hk z (hs.trans hz))
      have hn : x.regs 3 ≠ 0 := hv.symm ▸ word_nz ha
      exact ⟨zs,(on_nonzero _ hn ((plus_eq 3 3 0 x).thenRun hz)).mono (by omega),hp⟩

end VM

end SuperlinearMcsp.WordBlock
