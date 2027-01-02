/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RecordRows

/-!
# Replacing the direct failure-set predicate by the lookup verifier

The only appearance of the true failure set is in the specification.
The verifier itself sums over marks, flags, two sorting maps, sorted
tags, sorted table fields and all the returned rows.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Splice Disagreements
open scoped Classical

variable {X K W : Type} {m q b : ℕ} [Fintype W]

def lookup (R : Type*) [CommRing R] (b : ℕ) (p : LookupRows.Collector m q)
    (idx : Bool × K ≃ Fin m) (e : X ≃ K × W) (addr : K ↪ Binary W)
    (u : Base X K) (z : Lists X) [Fintype K] :=
  ∑ J : Finset (Bool × K), (-1 : R)^J.card *
    ∑ g : LookupRows.Guess m q (Row W),
      if LookupRows.verifies b p (rows e addr u z ∘ idx.symm)
        (idx ∘ requests u ∘ idx.symm) (claims e addr u z ∘ idx.symm)
        (J.map idx.toEmbedding) g then (1 : R) else 0

variable [Fintype K] {p : LookupRows.Collector m q}

theorem lookup_eq (R : Type*) [CommRing R] (hp : LookupRows.Collects b p)
    (idx : Bool × K ≃ Fin m) (e : X ≃ K × W) (addr : K ↪ Binary W)
    (u : Base X K) (z : Lists X) :
    lookup R b p idx e addr u z =
      SignedRepair.markedFailureSum (R := R) b (failures e u z) := by
  rw [lookup, SignedRepair.markedFailureSum, SignedRepair.boundedMarkers, filter_filter, sum_filter]
  apply sum_congr rfl
  intro J _
  simp only [LookupRows.lookup_sum R hp, rows_failed, card_map, map_subset_map, mul_ite,
    mul_one, mul_zero]

variable [Fintype X] [DecidableEq X] {R : Type*} [CommRing R]

def withLookup (p : LookupRows.Collector m q) (idx : Bool × K ≃ Fin m) (F : Pair X → R)
    (e : X ≃ K × W) (addr : K ↪ Binary W) (τ : Fin 48 → Equiv.Perm W)
    (code : Code (Binary W) W) (seed : Cube X) (fixed : Prescribed X) (d : Input X K) :=
  ∑ w : Missing X, testWeight F e addr τ code (fill d seed w) (aux fixed w) *
    lookup R (Fintype.card K / 2^20) p idx e addr (fill d seed w) (aux fixed w)

theorem withLookup_eq (hp : LookupRows.Collects (Fintype.card K / 2^20) p)
    (idx : Bool × K ≃ Fin m) (F : Pair X → R) (e : X ≃ K × W) (addr : K ↪ Binary W)
    (τ : Fin 48 → Equiv.Perm W) (code : Code (Binary W) W)
    (seed : Cube X) (fixed : Prescribed X) (d : Input X K) :
    withLookup p idx F e addr τ code seed fixed d = sumTest F e addr τ code seed fixed d := by
  unfold withLookup sumTest
  apply sum_congr rfl
  intro w _
  rw [lookup_eq R hp]

end SuperlinearMcsp.Records
