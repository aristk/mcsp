/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ScheduledLog
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.DeriveFintype

/-!
# Breaking the RAM path into equal blocks

Computing the state trajectory inside a block uses its own guesses.
The only extra proposals are the states at the block boundaries.
-/

namespace SuperlinearMcsp.ScheduledRam

open ChoiceTape Execution Memory

variable {σ α : Type} {W A base t q k : ℕ}

deriving instance Fintype for Execution.State

def serial (base : ℕ) (p : Code σ) : ℕ → State σ → List (Draw W A) → Log σ
  | _, s, [] => ⟨s,[]⟩
  | t, s, d :: ds =>
    let op := select p s d.1
    let tail := serial base p (t+1) (next d.2 op) ds
    ⟨tail.final,record base t d.2 op :: tail.rows⟩

theorem serial_walk (p : Code σ) (s : State σ) (u : Tape W A k) :
    serial base p t s (List.ofFn u) = walk base p k t s u := by
  induction k generalizing t s with
  | zero => rfl
  | succ k ih =>
    simp only [List.ofFn_succ,serial,walk,ih]
    rfl

theorem serial_append (p : Code σ) (s : State σ) (u v : List (Draw W A)) :
    serial base p t s (u ++ v) =
      let h := serial base p t s u
      let g := serial base p (t+u.length) h.final v
      ⟨g.final,h.rows ++ g.rows⟩ := by
  induction u generalizing t s with
  | nil => simp [serial]
  | cons d u ih =>
    simp only [List.cons_append, serial, ih, List.length_cons]
    rw [show t+1+u.length = t+(u.length+1) by omega]

def rowOf (x : Fin (q*k) → α) (i : Fin q) (j : Fin k) := x (finProdFinEquiv (i,j))

theorem rows_flat (x : Fin (q*k) → α) :
    (List.ofFn (fun i ↦ List.ofFn (rowOf x i))).flatten = List.ofFn x := by
  rw [List.ofFn_mul x]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext l
  exact congrArg x (Fin.ext (by rw [finProdFinEquiv_apply_val]; simp [Nat.mul_comm,Nat.add_comm]))

def chunk (base : ℕ) (p : Code σ) (t : ℕ) (u : Fin q → Tape W A k)
    (r : Fin (q+1) → State σ) (i : Fin q) :=
  walk base p k (t+i.val*k) (r i.castSucc) (u i)

def Aligned (base : ℕ) (p : Code σ) (t : ℕ) (s : State σ) (u : Fin q → Tape W A k)
    (r : Fin (q+1) → State σ) :=
  r 0 = s ∧ ∀ i : Fin q, r i.succ = (chunk base p t u r i).final

variable {p : Code σ} {s : State σ}

theorem cons_iff (u : Fin (q+1) → Tape W A k) (r : Fin (q+2) → State σ) :
    Aligned base p t s u r ↔ r 0 = s ∧
      Aligned base p (t+k) (walk base p k t s (u 0)).final (Fin.tail u) (Fin.tail r) := by
  unfold Aligned
  apply and_congr_right
  intro h
  rw [Fin.forall_fin_succ]
  simp only [chunk,Fin.castSucc_zero,h,Fin.val_zero,zero_mul,add_zero,Fin.tail,
    Fin.val_succ, Nat.succ_mul, Fin.castSucc_succ]
  simp only [show ∀ i : Fin q, t+(i.val*k+k) = t+k+i.val*k by intro i; omega]

theorem unique_states (base : ℕ) (p : Code σ) (t : ℕ) (s : State σ)
    (u : Fin q → Tape W A k) : ∃! r, Aligned base p t s u r := by
  induction q generalizing t s with
  | zero =>
    refine ⟨fun _ ↦ s,⟨rfl,fun i ↦ Fin.elim0 i⟩,?_⟩
    intro r hr
    funext i
    rw [Fin.eq_zero i]
    exact hr.1
  | succ q ih =>
    obtain ⟨r,hr,hu⟩ := ih (t+k) (walk base p k t s (u 0)).final (Fin.tail u)
    refine ⟨Fin.cons s r,(cons_iff ..).mpr ⟨Fin.cons_zero ..,by simpa using hr⟩,?_⟩
    intro z hz
    obtain ⟨h0,ht⟩ := (cons_iff ..).mp hz
    rw [← h0,← hu _ ht,Fin.cons_self_tail]

theorem alignment {u : Fin q → Tape W A k} {r : Fin (q+1) → State σ}
    (h : Aligned base p t s u r) :
    serial base p t s (List.ofFn (fun i ↦ List.ofFn (u i))).flatten =
      ⟨r (Fin.last q),(List.ofFn (fun i ↦ (chunk base p t u r i).rows)).flatten⟩ := by
  induction q generalizing s t with
  | zero =>
    rw [List.ofFn_zero,List.flatten_nil,serial,List.ofFn_zero,List.flatten_nil]
    rw [show Fin.last 0 = 0 by rfl,h.1]
  | succ q ih =>
    obtain ⟨h0,ht⟩ := (cons_iff ..).mp h
    rw [List.ofFn_succ,List.flatten_cons,serial_append,List.length_ofFn,serial_walk]
    dsimp only
    rw [show (fun i : Fin q ↦ List.ofFn (u i.succ)) =
      (fun i ↦ List.ofFn (Fin.tail u i)) from rfl,ih ht]
    rw [List.ofFn_succ,List.flatten_cons]
    simp only [chunk,Fin.tail,Fin.castSucc_zero,h0,Fin.val_zero,zero_mul,add_zero,
      Fin.val_succ,Nat.succ_mul,Fin.castSucc_succ,Fin.succ_last]
    simp only [show ∀ i : Fin q, t+(i.val*k+k) = t+k+i.val*k by intro i; omega]

theorem by_blocks {z : Tape W A (q*k)} {r : Fin (q+1) → State σ}
    (h : Aligned base p t s (rowOf z) r) :
    walk base p (q*k) t s z =
      ⟨r (Fin.last q),(List.ofFn (fun i ↦ (chunk base p t (rowOf z) r i).rows)).flatten⟩ := by
  simpa only [rows_flat,serial_walk] using alignment h

end SuperlinearMcsp.ScheduledRam
