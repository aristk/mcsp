/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockInvariant

/-!
# Sequential fetching of a bounded list of operands
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}


namespace VM

open Block


def fetchSeq : List (Fin 32) → Block 32
  | [] => skip
  | d :: ds => ((fetch d 2).thenDo (plus 2 2 10)).thenDo (fetchSeq ds)

structure Filled (x : Store 32 a) (ds : List (Fin 32)) (vs : List ℕ)
    (y : Store 32 a) : Prop where
  memory : y.memory = x.memory
  fixed : ∀ i, i ≠ 2 → i ∉ ds → y.regs i = x.regs i
  copied : ∀ i v, (i,v) ∈ ds.zip vs → y.regs i = wordOfNat a v

theorem fetched {x : Store 32 a} (ds : List (Fin 32)) (vs : List ℕ)
    (hds : ds.Nodup) (he : 2 ∉ ds) (hg : 10 ∉ ds)
    (hl : ds.length = vs.length) (ha : n + ds.length ≤ 2 ^ a)
    (hp : x.regs 2 = wordOfNat a n) (ho : x.regs 10 = wordOfNat a 1)
    (hv : ∀ j v, vs[j]? = some v → wordOfNat a (x.memory (n+j)) = wordOfNat a v) :
    ∃ y, (fetchSeq ds).Computes x (ds.length*2+1) y ∧ Filled x ds vs y := by
  induction ds generalizing n x vs with
  | nil =>
    refine ⟨x,skip_eq x,rfl,fun _ _ _ ↦ rfl,?_⟩
    simp
  | cons d ds ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [List.mem_cons,not_or,List.nodup_cons,List.length_cons] at he hg hds ha hl
      let z := (x.put d (wordOfNat a v)).put 2 (wordOfNat a (n+1))
      have hstep : ((fetch d 2).thenDo (plus 2 2 10)).Computes x 2 z := by
        have hh := (fetch_eq d 2 x).thenCompute (plus_eq 2 2 10 _)
        have hw := hv 0 v rfl
        simp only [Nat.add_zero] at hw
        rw [hp,word_val (by omega : n < 2 ^ a),hw,put_ne _ _ he.1,put_ne _ _ hg.1,hp,ho,
          word_add] at hh
        exact hh
      have hz : z.regs 10 = wordOfNat a 1 := by
        rw [show z = (x.put d (wordOfNat a v)).put 2 (wordOfNat a (n+1)) from rfl,
          put_ne _ _ (by decide),put_ne _ _ hg.1,ho]
      obtain ⟨y,hy,hy'⟩ := ih (x := z) vs hds.2 he.2 hg.2 (by omega) (n := n+1)
        (by omega) (put_eq _ _ _) hz (by
          intro j w hw
          rw [show n+1+j = n+(j+1) by omega]
          exact hv (j+1) w hw)
      refine ⟨y,(hstep.thenCompute hy).mono (by rw [List.length_cons]; omega),hy'.memory,?_,?_⟩
      · intro i hi h
        rw [List.mem_cons,not_or] at h
        rw [hy'.fixed i hi h.2]
        simp only [z,put_ne _ _ hi,put_ne _ _ h.1]
      · intro i w h
        rw [List.zip_cons_cons,List.mem_cons] at h
        rcases h with h|h
        · cases h
          rw [hy'.fixed _ (Ne.symm he.1) hds.1]
          simp only [z,put_ne _ _ (Ne.symm he.1),put_eq]
        exact hy'.copied _ _ h

end VM

end SuperlinearMcsp.WordBlock
