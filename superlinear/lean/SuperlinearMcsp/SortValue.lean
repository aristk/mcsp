/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortBatches
import SuperlinearMcsp.StageChecks

/-!
# Nine batch evaluations for one long routing test
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open Router Padding Subcalls
open scoped Classical

variable {V R : Type} {ℓ s t : ℕ}

abbrev Length (ℓ s : ℕ) := 2^ℓ*s
abbrev Long (ℓ s : ℕ) := Request (Length ℓ s)
abbrev Evidence (ℓ s t : ℕ) := Witness ℓ s t (Triple (Length ℓ s))
abbrev Batches (ℓ s : ℕ) (V R : Type) := (Word ℓ → Call (Fin (s+s)) V) → R

def scans (e : Slots ℓ s t) (c : Long ℓ s) (w : Evidence ℓ s t) : Prop :=
  stageScans e (after c) w

theorem routed_iff (e : Slots ℓ s t) (c : Long ℓ s) (w : Evidence ℓ s t) :
    routed e c w ↔
      ready (block (before c ∘ finProdFinEquiv)) (block w.localRows) w.firstMaps ∧
      ready (block (w.localRows ∘ (middle ℓ s).symm)) (flat e w.log.rows) w.log.mid ∧
      ready (flat e (jump w.log.rows)) (block (after c ∘ finProdFinEquiv)) w.log.last ∧
      scans e c w :=
  checks_iff e (before c) (after c) w

variable [CommSemiring R]

def term (e : Slots ℓ s t) (f : Fin (Length ℓ s + 1) ↪ V)
    (T : Batches ℓ s V R) (c : Long ℓ s) (w : Evidence ℓ s t) : R :=
  evaluate f T (block (before c ∘ finProdFinEquiv)) (block w.localRows) w.firstMaps *
  evaluate f T (block (w.localRows ∘ (middle ℓ s).symm)) (flat e w.log.rows) w.log.mid *
  evaluate f T (flat e (jump w.log.rows)) (block (after c ∘ finProdFinEquiv)) w.log.last *
  (if scans e c w then 1 else 0)

def longTest (e : Slots ℓ s t) (f : Fin (Length ℓ s + 1) ↪ V)
    (T : Batches ℓ s V R) (c : Long ℓ s) : R :=
  ∑ w, term e f T c w

private theorem product (a b : Prop) [Decidable a] [Decidable b] :
    (if a then (1 : R) else 0) * (if b then 1 else 0) = if a ∧ b then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb]

variable {f : Fin (Length ℓ s + 1) ↪ V} {T : Batches ℓ s V R} {L : Finset V}

theorem term_eq (e : Slots ℓ s t) (hf : ∀ a, f a ∈ L) (hT : Exact L T)
    (c : Long ℓ s) (w : Evidence ℓ s t) :
    term e f T c w = if routed e c w then 1 else 0 := by
  unfold term
  rw [evaluate_eq hf hT, evaluate_eq hf hT,evaluate_eq hf hT,
    product, product, product]
  exact if_congr (by simp only [routed_iff,and_assoc]) rfl rfl

theorem longTest_eq (e : Slots ℓ s t) (hf : ∀ a, f a ∈ L) (hT : Exact L T)
    (c : Long ℓ s) (hsize : 2^ℓ * 2^ℓ ≤ s) (ht : 2*s / 2^ℓ ≤ t) :
    longTest e f T c = if Good c then 1 else 0 := by
  unfold longTest
  simp_rw [term_eq e hf hT]
  exact route_sum R e c hsize ht

end SuperlinearMcsp.ThreeStage
