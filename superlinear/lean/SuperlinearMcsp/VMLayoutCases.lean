/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMSettings

/-!
# Branching on the first successful layout test
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns.Cases

open Expr Fragment WordRead
open scoped Classical

variable {a T W U V : ℕ} {ι : Type} {check emit check' emit' : ι → Fragment a}
    {ro s : Data a} {Inv Post : Data a → Prop} {target : ι}

def dispatch (check emit : ι → Fragment a) : List ι → Fragment a
  | [] => ⟨0,fun _ _ ↦ [],fun _ _ ↦ rfl⟩
  | i :: is => check i ;;ᵥ Fragment.choose (first a) (emit i) (dispatch check emit is)

theorem sizes (hc : ∀ i, (check i).size ≤ U) (he : ∀ i, (emit i).size ≤ V)
    (xs : List ι) : (dispatch check emit xs).size ≤ xs.length * (U+1+V) := by
  induction xs with
  | nil => simp [dispatch]
  | cons i is ih =>
    rw [dispatch,List.length_cons,Nat.succ_mul]
    change (check i).size + (1+(emit i).size+(dispatch check emit is).size) ≤ _
    have := hc i
    have := he i
    omega

theorem equal (hc : ∀ i, (check i).size = (check' i).size)
    (he : ∀ i, (emit i).size = (emit' i).size)
    (xs : List ι) : (dispatch check emit xs).size = (dispatch check' emit' xs).size := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [dispatch,dispatch]
    change (check i).size + (1+(emit i).size+(dispatch check emit is).size) =
      (check' i).size + (1+(emit' i).size+(dispatch check' emit' is).size)
    rw [hc,he,ih]

/-- Every test preserves the same packed choices. The distinguished writer is
run once regardless of how many layout comparisons preceded it. -/
theorem runs (hc : ∀ i s, Inv s → (check i).Runs ro s T
      (fun t ↦ Inv t ∧ (t (first a) ≠ 0 ↔ target = i)))
    (he : ∀ s, Inv s → (emit target).Runs ro s W Post)
    (xs : List ι) (hx : target ∈ xs) (hs : Inv s) :
    (dispatch check emit xs).Runs ro s (xs.length*(T+1)+W) Post := by
  induction xs generalizing s with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons i is ih =>
    rw [dispatch,List.length_cons,Nat.succ_mul,
      show is.length * (T+1) + (T+1) + W = T + (is.length*(T+1)+W+1) by omega]
    apply (hc i s hs).then_run
    intro t ht
    apply Runs.choose
    · intro hz
      have hne : target ≠ i := fun h ↦ (ht.2.mpr h) hz
      exact ih (List.mem_cons.mp hx |>.resolve_left hne) ht.1
    · intro hz
      rw [← ht.2.mp hz]
      exact (he _ ht.1).weaken (Nat.le_add_left _ _) (fun _ ↦ id)

variable [Fintype ι]

def all (check emit : ι → Fragment a) := dispatch check emit (Finset.univ.toList)

theorem all_bound (hc : ∀ i, (check i).size ≤ U) (he : ∀ i, (emit i).size ≤ V) :
    (all check emit).size ≤ Fintype.card ι * (U+1+V) := by
  simpa only [all,Finset.length_toList,Finset.card_univ] using sizes hc he Finset.univ.toList

theorem all_runs (hc : ∀ i s, Inv s → (check i).Runs ro s T
      (fun t ↦ Inv t ∧ (t (first a) ≠ 0 ↔ target = i)))
    (he : ∀ s, Inv s → (emit target).Runs ro s W Post) (hs : Inv s) :
    (all check emit).Runs ro s (Fintype.card ι*(T+1)+W) Post := by
  have hh := runs hc he Finset.univ.toList (by simp) hs
  rw [Finset.length_toList,Finset.card_univ] at hh
  exact hh

end SuperlinearMcsp.WordBlock.VM.Columns.Cases
