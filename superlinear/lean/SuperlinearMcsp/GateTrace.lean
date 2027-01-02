/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CircuitSLP
import SuperlinearMcsp.Enumeration
import SuperlinearMcsp.Verifier

/-!
# Gate records in section 8.1

Check a guessed bit for each gate of the actual binary circuit, in creation
order. Supply copies of earlier signals by reading the same environment entry.
The accepting flag is the original output after the unique correct record.
-/

namespace SuperlinearMcsp.GateTrace

open Research.B2 DenseMcsp Parity Enumeration Weighted Verifier

abbrev Instructions := List (Gate × RWire × RWire)

def fill : Instructions → Tape → Tape
  | [], _ => []
  | (g, a, b) :: gs, env =>
    let v := g (lookR env a) (lookR env b)
    v :: fill gs (v :: env)

def accept (out : RWire) : Instructions → Tape → Tape → Bool
  | [], env, [] => lookR env out
  | (g, a, b) :: gs, env, v :: vs =>
    (v == g (lookR env a) (lookR env b)) && accept out gs (v :: env) vs
  | _, _, _ => false

theorem length_fill (gs : Instructions) (env : Tape) : (fill gs env).length = gs.length := by
  induction gs generalizing env with
  | nil => rfl
  | cons g gs ih => simp [fill, ih]

theorem unique (out : RWire) (gs : Instructions) (env vs : Tape) :
    accept out gs env vs = true ↔ vs = fill gs env ∧ lookR (runG gs env) out = true := by
  induction gs generalizing env vs with
  | nil => cases vs <;> simp [accept, fill, runG]
  | cons g gs ih =>
    obtain ⟨f, a, b⟩ := g
    cases vs with
    | nil => simp [accept, fill]
    | cons v vs =>
      simp only [accept, Bool.and_eq_true, beq_iff_eq, ih, fill, runG, List.cons.injEq]
      constructor
      · rintro ⟨rfl, ht, ho⟩
        exact ⟨⟨rfl, ht⟩, ho⟩
      · rintro ⟨⟨rfl, ht⟩, ho⟩
        exact ⟨rfl, ht, ho⟩

theorem sum_unique (xs : Tape) (a : Bool) :
    sumBits xs.length (fun u ↦ (u == xs) && a) = a := by
  induction xs with
  | nil => simp [sumBits]
  | cons b xs ih => cases b <;> simp [sumBits, ih, Parity.sum_zero]

theorem sum_unique_weighted {p : ℕ} (xs : Tape) (a : ZMod p) :
    sumPrivate xs.length (fun u ↦ if u = xs then a else 0) = a := by
  induction xs with
  | nil => simp [sumPrivate]
  | cons b xs ih => cases b <;> simp [sumPrivate, ih, Verifier.sum_zero]

def check {n : ℕ} (c : Circuit n) (x : Fin n → Bool) :=
  accept (circOutRel c) (circGates c) (List.ofFn x)

theorem forced {n : ℕ} (c : Circuit n) (x : Fin n → Bool) (u : Tape) :
    check c x u =
      ((u == fill (circGates c) (List.ofFn x)) && c.eval x) := by
  rw [Bool.eq_iff_iff, check, unique, circuit_eval_run, Bool.and_eq_true, beq_iff_eq]

theorem gate_parity {n : ℕ} (c : Circuit n) (x : Fin n → Bool) :
    sumBits c.cost (check c x) = c.eval x := by
  have he : c.cost = (fill (circGates c) (List.ofFn x)).length := by
    rw [length_fill, length_circGates]
  rw [he]
  refine Eq.trans (sum_congr (fun u _ ↦ forced c x u)) ?_
  exact sum_unique _ _

theorem gate_weight {p n : ℕ} (c : Circuit n) (x : Fin n → Bool) (a : ZMod p) :
    sumPrivate c.cost (fun u ↦ if check c x u then a else 0) =
      if c.eval x then a else 0 := by
  let xs := fill (circGates c) (List.ofFn x)
  have he : c.cost = xs.length := by rw [length_fill, length_circGates]
  rw [he]
  have hx : (fun u ↦ if check c x u then a else 0) =
      (fun u ↦ if u = xs then (if c.eval x then a else 0) else 0) := by
    funext u
    simp only [forced, Bool.and_eq_true, beq_iff_eq, ite_and, xs]
  rw [hx, sum_unique_weighted]

/-- Summing first over gate records and then over private inputs recovers the
exact parity test used by the bounded search. -/
theorem parity_test {n r : ℕ} (c : Circuit (n + r)) (x : Tape) :
    sumBits (r + c.cost) (fun u ↦ check c
      (fun i ↦ (x ++ u.take r).getD i.val false) (u.drop r)) = run n r c x := by
  rw [sum_join r c.cost (fun z v ↦ check c (fun i ↦ (x ++ z).getD i.val false) v)]
  simp only [gate_parity, run]

end SuperlinearMcsp.GateTrace
