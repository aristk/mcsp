/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BatchExact

/-!
# The explicit batch program

The same local description can be used at every node at a given
depth. The two calls to the child evaluator multiply their separate
sums. They do not share any guessed values.
-/

noncomputable section

namespace SuperlinearMcsp.BatchRows

open Finset Subcalls Records Splice Disagreements
open scoped Classical

variable {X W R : Type} {k m q : ℕ}

abbrev Count (d : ℕ) := Fin (4^d)
abbrev Family (d k : ℕ) (W : Type) := Count d → Instance (Fin k) W
abbrev Stage (X W : Type) (k m q : ℕ) := Setup X (Fin k) W m q

def group (d : ℕ) : Grouping (Count d) (Count (d+1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ 4 d).symm)

def prefixes (k q : ℕ) (hk : 64*q = k) : Prefixes (Fin (q+q)) (Fin k) :=
  let prefixPair : Fin 4 × Fin 8 ≃ Fin 32 := finProdFinEquiv
  ((Equiv.prodCongr prefixPair (Equiv.refl _)).trans finProdFinEquiv).trans
    (finCongr (show 32 * (q+q) = k by omega))

def sorted (c : Instance (Fin k) W) := ∀ j,
  (c.a (Tuple.sort c.a j), Tuple.sort c.a j, c.x (Tuple.sort c.a j)) = (j,c.p j,c.y j)

theorem sorted_iff (c : Instance (Fin k) W) : sorted c ↔ Good c :=
  (Stable.by_address c.a c.p c.x c.y).symm

variable [CommRing R] [Fintype X] [DecidableEq X] [Fintype W]

def run (F : Pair X → R) (e : Prefixes (Fin (q+q)) (Fin k)) :
    (d : ℕ) → (Fin d → Stage X W k m q) → Family d k W → R
  | 0, _, c => if sorted (c 0) then 1 else 0
  | d+1, s, c =>
    let next := run F e d (fun i ↦ s i.succ)
    node ((s 0).plan F) (group d) e next next c

variable (F : Pair X → R) (e : Prefixes (Fin (q+q)) (Fin k))

theorem leaf (L : Finset (Binary W)) (s : Fin 0 → Stage X W k m q) :
    Exact L (run F e 0 s) := by
  intro c _
  have he : sorted (c 0) ↔ BundleOK c := (sorted_iff _).trans
    ⟨fun h i ↦ by rw [show i = (0 : Count 0) by exact Subsingleton.elim (α := Fin 1) _ _]; exact h,
      fun h ↦ h 0⟩
  rw [run]
  exact if_congr he rfl rfl

theorem step {d : ℕ} {s : Stage X W k m q} {t : Fin d → Stage X W k m q}
    {L L' : Finset (Binary W)} (hs : Implements (s.plan F) L L')
    (ht : Exact L' (run F e d t)) :
    Exact L (run F e (d+1) (Fin.cases s t)) := by
  intro c hc
  rw [run]
  simp only [Fin.cases_zero, Fin.cases_succ]
  exact hs.node (group d) e ht ht c hc

end SuperlinearMcsp.BatchRows
