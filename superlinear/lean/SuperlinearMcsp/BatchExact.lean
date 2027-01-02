/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BatchRows

/-!
# A concrete lookup plan implements a step of exact routing

The forward and backward calls contain no extra predicates. All tests
which remain at the parent are on the guessed data, their neighbors,
the counts of flags and the prescribed relation calls.
-/

noncomputable section

namespace SuperlinearMcsp.BatchRows.Setup

open Finset Subcalls Records Splice Disagreements LookupRows
open scoped Classical

variable {X K W R : Type} {m q : ℕ} [Fintype K] [Fintype X] [DecidableEq X] [CommRing R]
  (s : Setup X K W m q) (F : Pair X → R)

def weight (c : Instance K W) (w : Choice X K W m q) :=
  testWeight F s.e s.addr s.τ s.code (s.base c w) (s.lists w) * (-1 : R)^w.2.1.card

def plan : Plan K (Binary W) (Fin (q+q)) (Choice X K W m q) R where
  factor c w := if s.checks c w then s.weight F c w else 0
  front := s.go
  rear _ w := back w.2.2.2

theorem term_eq (c : Instance K W) (w : Choice X K W m q) :
    (s.plan F).term c w = s.weight F c w *
      (if verifies (Fintype.card K / 2^20) s.collect (s.table c w) (s.indices c w)
        (s.saved c w) (s.marks w) w.2.2 then 1 else 0) := by
  simp only [correct, Plan.term, plan]
  by_cases h : s.checks c w <;> simp [h]

variable [Fintype W]

set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

theorem sum_eq (hp : Collects (Fintype.card K / 2^20) s.collect) (c : Instance K W) :
    (∑ w, (s.plan F).term c w) = sumTest F s.e s.addr s.τ s.code s.seed s.fixed (input s.e c) := by
  rw [← withLookup_eq hp s.idx]
  unfold withLookup lookup
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro J _
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro g _
  rw [term_eq, weight, mul_assoc]
  rfl

variable {s F} {L L' : Finset (Binary W)}

theorem implements (hp : Collects (Fintype.card K / 2^20) s.collect)
    (hi : s.Includes L L')
    (h : ∀ d : Input X K, (∀ i, split s.e d.data.1 i ∈ L) →
      sumTest F s.e s.addr s.τ s.code s.seed s.fixed d = if target s.e d then 1 else 0) :
    Implements (s.plan F) L L' := by
  constructor
  · intro c ha
    rw [s.sum_eq F hp, h _ (fun i ↦ by simp only [input,word]; exact ha i)]
    exact if_congr (target_iff _ _) rfl rfl
  · intro c ha w
    exact ahead_within hi.zero hi.tag (hi.table w ha)
  · intro c ha w hf
    exact back_within hi.zero (hi.table w ha) (tag := s.tag) (x := s.places c w) hf

end SuperlinearMcsp.BatchRows.Setup
