/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BlockWalk
import SuperlinearMcsp.ScheduledSort
import SuperlinearMcsp.BoundaryMasks

/-!
# Where each block gets its records

The initialization bits of a block are its own input, and the padding
addresses form a fixed interval. Concatenating the local rows is a
permutation of the global chronological log including all padding.
-/

namespace SuperlinearMcsp.ScheduledRam

open Initialization Memory WordRead Execution ChoiceTape LogBuffer
open scoped Classical

variable {α σ : Type} {q w k W A t base : ℕ}

def concatenate (v : Fin q → List α) := (List.ofFn v).flatten

theorem distribute (u v : Fin q → List α) :
    (concatenate (fun i ↦ u i ++ v i)).Perm (concatenate u ++ concatenate v) := by
  induction q with
  | zero => simp [concatenate]
  | succ q ih =>
    simp only [concatenate,List.ofFn_succ,List.flatten_cons,List.append_assoc]
    have h := ih (Fin.tail u) (Fin.tail v)
    simp only [concatenate,Fin.tail] at h
    apply List.Perm.append_left
    apply (h.append_left _).trans
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem initial_append (xs ys : Bits) (a : ℕ) :
    init a (xs ++ ys) = init a xs ++ init (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [init]
  | cons x xs ih =>
    simp only [init,List.cons_append,List.length_cons,ih]
    rw [show a+1+xs.length = a+(xs.length+1) by omega]

theorem intervals (a : ℕ) (u : Fin q → Bits) (hl : ∀ i, (u i).length = w) :
    concatenate (fun i ↦ init (a+i.val*w) (u i)) = init a (concatenate u) := by
  induction q generalizing a with
  | zero => simp [concatenate,init]
  | succ q ih =>
    simp only [concatenate,List.ofFn_succ,List.flatten_cons,initial_append,hl,
      Fin.val_zero,zero_mul,add_zero,Fin.val_succ,Nat.succ_mul]
    have h := ih (a+w) (Fin.tail u) (fun i ↦ hl i.succ)
    simp only [concatenate,Fin.tail] at h
    simp only [show ∀ i : Fin q, a+(i.val*w+w) = a+w+i.val*w by intro i; omega]
    exact congrArg (init a (u 0) ++ ·) h

theorem initial_bits (u : Fin (q*w) → Bool) :
    concatenate (fun i ↦ init (i.val*w) (List.ofFn (rowOf u i))) = init 0 (List.ofFn u) := by
  simpa only [zero_add,concatenate,rows_flat] using intervals (w := w) 0
    (fun i ↦ List.ofFn (rowOf u i)) (fun _ ↦ List.length_ofFn)

theorem padding (a q w : ℕ) :
    concatenate (fun i : Fin q ↦ dummy (a+i.val*w) w) = dummy a (q*w) := by
  have he : concatenate (fun _ : Fin q ↦ List.replicate w false) =
      List.replicate (q*w) false := by
    induction q with
    | zero => simp [concatenate]
    | succ q ih =>
      rw [concatenate,List.ofFn_succ,List.flatten_cons,Nat.succ_mul,Nat.add_comm,
        List.replicate_add]
      exact congrArg (List.replicate w false ++ ·) ih
  unfold dummy
  rw [← he]
  exact intervals _ _ (by simp)

variable {s : State σ} {p : Code σ} {u : Tape W A (q*k)} {r : Fin (q+1) → State σ}

def groupLog (base d : ℕ) (p : Code σ) (x : Fin (q*w) → Bool) (u : Tape W A (q*k))
    (r : Fin (q+1) → State σ) (i : Fin q) :=
  init (i.val*w) (List.ofFn (rowOf x i)) ++
    (chunk base p 1 (rowOf u) r i).rows ++ dummy (base+1+i.val*d) d

theorem group_length (x : Fin (q*w) → Bool) (d : ℕ) (i : Fin q) :
    (groupLog base d p x u r i).length = w+k+d := by
  simp only [groupLog,List.length_append,init_length,List.length_ofFn,chunk,walk_length,
    dummy,List.length_replicate]

theorem grouped (x : Fin (q*w) → Bool) (d : ℕ) (h : Aligned base p 1 s (rowOf u) r) :
    (concatenate (groupLog base d p x u r)).Perm
      (records (List.ofFn x) (walk base p (q*k) 1 s u).rows (base+1) (q*d)) := by
  rw [by_blocks h, records, real, ← initial_bits (q := q) (w := w) x, ← padding]
  unfold groupLog
  exact (distribute _ _).trans ((distribute _ _).append_right _)

end SuperlinearMcsp.ScheduledRam
