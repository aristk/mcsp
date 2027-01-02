/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockVerifier
import SuperlinearMcsp.AccessPins
import SuperlinearMcsp.PrepareBlocks

/-!
# Unrolling a step circuit with one memory record per tick

The first clock value may depend on the block index. One circuit
produces the next state and the four fields of the record together.
Earlier slots only contribute live wires when the tail is checked.
-/

noncomputable section

namespace SuperlinearMcsp.TickCost

open Execution ChoiceTape BoundedRam AccessKeys AccessPins ParityCost
open ScheduledRam
open Research.B2 Research.LookupBank Wires

variable {I σ : Type} {a n c : ℕ}

abbrev Words (a : ℕ) := Draw (2^a) (2^(a+1))
abbrev Choices (a n : ℕ) := ScheduledRam.Tape (2^a) (2^(a+1)) n
abbrev draw (a : ℕ) := (integer (2^a) a).pair (integer (2^(a+1)) (a+1))
abbrev draws (a n : ℕ) := (draw a).family (Fin n)
abbrev entries (a n : ℕ) := (key (a+1)).family (Fin n)

theorem compact_draws (a n : ℕ) : Compact (draws a n) (n*(a+(a+1)+1+1)) :=
  ((Compact.integer rfl).pair (Compact.integer rfl)).array n

def step (p : Code σ) (t : ℕ) (s : State σ) (z : Words a) :=
  let op := select (clip a (a+1) p) s z.1.val
  (next z.2.val op, AccessKeys.pack (a+1) (record (2^a) t z.2.val op))

def recordAt (p : Code σ) (t : ℕ) (s : State σ) (z : Choices a n) :=
  let log := walk (2^a) (clip a (a+1) p) n t s z
  (log.final, asRow n (a+1) log.rows (walk_length _ _ z))

theorem record_succ (p : Code σ) (t : ℕ) (s : State σ) (z : Choices a (n+1)) :
    recordAt p t s z =
      let q := step p t s (z 0)
      let r := recordAt p (t+1) q.1 (Fin.tail z)
      (r.1, Fin.cons q.2 r.2) := by
  refine Prod.ext rfl (funext fun i ↦ ?_)
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]
    rfl
  · simp only [Fin.cons_succ]
    rfl

variable (R : Ports I) (P : Ports (State σ)) (p : Code σ) (start : I → ℕ)

def One (a c : ℕ) :=
  Prepares (R.pair (P.pair (draw a))) (P.pair (key (a+1)))
    (fun u ↦ step p (start u.1) u.2.1 u.2.2) c

theorem unroll (n : ℕ)
    (ht : ∀ j, j < n → One R P p (fun i ↦ start i + j) a c) :
    Prepares (R.pair (P.pair (draws a n))) (P.pair (entries a n))
      (fun u ↦ recordAt p (start u.1) u.2.1 u.2.2) (n*c) := by
  induction n generalizing start with
  | zero =>
    rw [zero_mul]
    exact Prepares.free (fun hx ↦ ⟨hx.2.1,fun j ↦ Fin.elim0 j⟩)
  | succ n ih =>
    have h₀ := ht 0 (Nat.zero_lt_succ n)
    have h₁ := ih (fun i ↦ start i+1) (by
      intro j hj
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using ht (j+1) (by omega))
    intro N A l x hx hs
    let first := fun v ↦ ((x v).1,(x v).2.1,(x v).2.2 0)
    obtain ⟨B,hAB,hB,hstep⟩ := h₀ first ⟨hx.1,hx.2.1,hx.2.2 0⟩ hs
    let row v := step p (start (x v).1) (x v).2.1 ((x v).2.2 0)
    let tail := fun v ↦ ((x v).1,(row v).1,Fin.tail (x v).2.2)
    obtain ⟨C,hBC,hC,hrest⟩ := h₁ tail
      ⟨R.more hx.1 hAB,hstep.1,fun i ↦ (draw a).more (hx.2.2 i.succ) hAB⟩ hB
    refine ⟨C,hAB.trans hBC,?_,hrest.1,?_⟩
    · rwa [Nat.succ_mul,Nat.add_comm (n*c),← Nat.add_assoc]
    · intro i
      simp only [Function.comp_apply,record_succ]
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero]
        exact (key (a+1)).more hstep.2 hBC
      · simp only [Fin.cons_succ]
        exact hrest.2 j

end SuperlinearMcsp.TickCost
