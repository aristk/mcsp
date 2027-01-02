/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ScheduledRam

/-!
# Counting the padded executions

The streaming verifier need only guess two bounded words on each tick.
Replay forces the second word to be the old value at the selected address.
On all non-guess instructions the first word is forced to zero for any
accepting continuation. These facts give equality of natural counts.
-/

noncomputable section

namespace SuperlinearMcsp.ScheduledRam

open ChoiceTape Execution Memory BoundedRam Initialization LogBuffer
open scoped Classical

variable {σ : Type} {W A base n t b : ℕ}

def score (m : Mem) (z : Log σ) : ℕ :=
  if consistent m z.rows then (accepting z.final).toNat else 0

def tally (base W A : ℕ) (p : Code σ) (n t : ℕ) (s : State σ) (m : Mem) :=
  ∑ u : Tape W A n, score m (walk base p n t s u)

structure Safe (base b : ℕ) (m : Mem) : Prop where
  blank : m base = 0
  bounded : ∀ i, m i < 2 ^ b

def update (base t : ℕ) (m : Mem) (op : Step σ) :=
  write m (record base t (m (addr base op)) op)

variable {m : Mem}

theorem update_internal (hm : Safe base b m) (t : ℕ) (s : State σ) :
    update base t m (.internal s) = m := by
  funext i
  by_cases he : i = base
  · subst i
    simp [update,write,record,addr,after,hm.blank]
  · simp [update,write,record,addr,after,he]

theorem update_load (base t : ℕ) (m : Mem) (i : ℕ) (k : ℕ → State σ) :
    update base t m (.load i k) = m := read_id m i t

theorem Safe.update {op : Step σ} (hm : Safe base b m) (ho : FitsOp base b op) (t : ℕ) :
    Safe base b (ScheduledRam.update base t m op) := by
  cases op with
  | internal => rwa [update_internal hm]
  | load => rwa [update_load]
  | store i v s =>
    change i < base ∧ v < 2^b at ho
    constructor
    · simp [ScheduledRam.update,write,record,addr,Ne.symm (Nat.ne_of_lt ho.1),hm.blank]
    · intro j
      by_cases he : j = i
      · simpa [ScheduledRam.update,write,record,addr,after,he] using ho.2
      · simpa [ScheduledRam.update,write,record,addr,after,he] using hm.bounded j

theorem tally_step (base W b : ℕ) (p : Code σ) (n t : ℕ) (s : State σ) (hm : Safe base b m) :
    tally base W (2^b) p (n+1) t s m = ∑ d : Fin W,
      let op := select p s d
      tally base W (2^b) p n (t+1) (next (m (addr base op)) op) (update base t m op) := by
  let e : Draw W (2^b) × Tape W (2^b) n ≃ Tape W (2^b) (n+1) :=
    Fin.consEquiv (fun _ : Fin (n+1) ↦ Draw W (2^b))
  unfold tally
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  let op := select p s d
  let v : Fin (2^b) := ⟨_,hm.bounded (addr base op)⟩
  rw [Finset.sum_eq_single v]
  · apply Finset.sum_congr rfl
    intro u _
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, walk, Fin.cons_zero, Fin.tail_cons,
      score, consistent, record, v, op, true_and, update]
    congr 1
  · intro j _ hj
    have ne : j.val ≠ m (addr base (select p s d)) := fun h ↦ hj (Fin.ext h)
    apply Finset.sum_eq_zero
    intro u _
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, walk, Fin.cons_zero,
      score, consistent, record,ne,false_and, ↓reduceIte]
  · simp

theorem first {f : Fin W → ℕ} (hw : 0 < W) (h : ∀ d, d.val ≠ 0 → f d = 0) :
    ∑ d, f d = f ⟨0,hw⟩ := by
  exact Finset.sum_eq_single _ (fun d _ hd ↦ h d fun e ↦ hd (Fin.ext e)) (by simp)

theorem draws (W : ℕ) (f : ℕ → ℕ) :
    ∑ d : Fin W, f d.val = ((List.range W).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range, ← List.sum_toFinset f List.nodup_range, List.toFinset_range]

theorem path_step (hw : 0 < W) (p : Code σ) (s : State σ) (n t : ℕ)
    (hm : Safe base b m) :
    (∑ d : Fin W,
      let op := select p s d
      runPaths p W n (next (m (addr base op)) op) (update base t m op)) =
    runPaths p W (n+1) s m := by
  cases s with
  | halt u =>
    simp only [select,next,runPaths]
    rw [first hw]
    · simp
    · intro d hd
      simp [hd]
  | live r =>
    rw [runPaths]
    cases he : p r with
    | guess k =>
      simp only [select,he,next,update_internal hm]
      exact draws W (fun d ↦ runPaths p W n (k d) m)
    | ordinary act =>
      simp only [select,he]
      rw [first hw]
      · cases act with
        | internal => simp only [↓reduceIte,next,update_internal hm]
        | load => simp only [↓reduceIte,next,addr,update_load]
        | store => rfl
      · intro d hd
        simp [hd,next,runPaths]

theorem paths (hw : 0 < W) (p : Code σ) (hp : InBounds p base b) (n t : ℕ)
    (s : State σ) (hm : Safe base b m) :
    tally base W (2^b) p n t s m = runPaths p W n s m := by
  induction n generalizing m s t with
  | zero =>
    cases s <;> simp [tally,score,walk,consistent,accepting,runPaths]
  | succ n ih =>
    rw [tally_step _ _ _ _ _ _ _ hm]
    refine Eq.trans ?_ (path_step hw p s n t hm)
    apply Fintype.sum_congr
    intro d
    exact ih _ _ (hm.update (fits p hp s d) t)

end SuperlinearMcsp.ScheduledRam
