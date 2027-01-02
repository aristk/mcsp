/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Visits
import SuperlinearMcsp.SignedRepair

/-!
# An exact weighted sum for the records of Sections 3–6

The five prescribed lists depend on the support and the input alphabet
only. A single choice works for every weighting, even over different
rings. No assumptions on the weights inside the support are needed
except that they equal one on word permutations.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Neighbors Splice Disagreements
open scoped Classical

variable {X K W R : Type*} [CommRing R]

def Normalized (e : X ≃ K × W) (F : Pair X → R) :=
  ∀ p : K → K, Function.Bijective p → ∀ v, Wordwise e p v → F v = 1

def Supported (S : Finset (Pair X)) (F : Pair X → R) :=
  ∀ v, F v ≠ 0 → v ∈ S

variable [Fintype X] [DecidableEq X]

def testWeight (F : Pair X → R) (e : X ≃ K × W) (addr : K ↪ Binary W)
    (τ : Fin 48 → Equiv.Perm W) (code : Code (Binary W) W) (u : Base X K) (z : Lists X) :=
  ∏ i, F (visits e addr τ code u z i)

variable {S : Finset (Pair X)} {F : Pair X → R} {e : X ≃ K × W}
  {addr : K ↪ Binary W} {τ : Fin 48 → Equiv.Perm W} {code : Code (Binary W) W}
  {u : Base X K} {z : Lists X}

private theorem factor_ne_zero {I : Type*} [Fintype I] (f : I → R)
    (h : (∏ i, f i) ≠ 0) (i : I) : f i ≠ 0 :=
  fun hi ↦ h (prod_eq_zero (mem_univ i) hi)

theorem nonzero_accepts (hf : Supported S F) (h : testWeight F e addr τ code u z ≠ 0) :
    Accepts S e addr τ code u z := by
  apply visits_iff.mp
  intro i
  exact hf _ (factor_ne_zero (fun j ↦ F (visits e addr τ code u z j)) h i)

variable [Fintype K]

theorem Complete.weight (h : Complete e u z) (hf : Normalized e F) :
    testWeight F e addr τ code u z = 1 := by
  let T := univ.filter (fun v ↦ F v = 1)
  have ht : Contains e T := fun p hp v hv ↦ mem_filter.mpr ⟨mem_univ _, hf p hp v hv⟩
  have hall := visits_iff.mpr (h.accepts (addr := addr) (τ := τ) (code := code) ht)
  exact prod_eq_one fun i _ ↦ (mem_filter.mp (hall i)).2

def sumTest (F : Pair X → R) (e : X ≃ K × W) (addr : K ↪ Binary W)
    (τ : Fin 48 → Equiv.Perm W) (code : Code (Binary W) W)
    (seed : Cube X) (q : Prescribed X) (d : Input X K) :=
  ∑ w : Missing X, testWeight F e addr τ code (fill d seed w) (aux q w) *
    SignedRepair.markedFailureSum (Fintype.card K / 2 ^ 20)
      (failures e (fill d seed w) (aux q w))

theorem exact_at (seed : Cube X) (q : Prescribed X) (d : Input X K)
    (hf : Supported S F) (hg : Normalized e F)
    (hs : ∀ w, Accepts S e addr τ code (fill d seed w) (aux q w) →
      2 ^ 20 * errors e (fill d seed w) (aux q w) ≤ Fintype.card K) :
    sumTest F e addr τ code seed q d = if target e d then 1 else 0 := by
  apply SignedRepair.exactWeightedRepair (Fintype.card K / 2 ^ 20)
    (fun w ↦ failures e (fill d seed w) (aux q w))
    (fun w ↦ testWeight F e addr τ code (fill d seed w) (aux q w)) (target e d)
  · exact ⟨fun h ↦ ⟨expected e d seed q, unique_completion.mpr ⟨h,rfl⟩⟩,
      fun ⟨_,h⟩ ↦ (unique_completion.mp h).1⟩
  · intro w hw
    exact (failures_empty.mp hw).weight hg
  · intro w hw
    by_contra hn
    have := hs w (nonzero_accepts hf hn)
    rw [failures_card] at hw
    omega
  · intro a b ha hb
    exact (unique_completion.mp ha).2.symm.trans (unique_completion.mp hb).2

section Bounds

variable {n : ℕ} [Nonempty K] [Fintype W] [Nonempty W] [DecidableEq W] [DecidableEq K]

set_option exponentiation.threshold 300

theorem exact_lists (rounds : Rounds n) (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : Separates code) (ht : 2 ^ 264 ≤ n) {T : Finset (Pair (Fin n))}
    (lo : 2 ^ n ≤ T.card) (hi : T.card ≤ 2 ^ n * 2 ^ allowance n)
    (e : Fin n ≃ K × W) (addr : K ↪ Binary W) {A : Finset (Bits n)}
    (ha : A.card ≤ 2 ^ allowance n) (hk : Fintype.card (K → K) ≤ 2 ^ allowance n) :
    ∃ (seed : Bits n) (q : Prescribed (Fin n)), ∀ (R : Type*) [CommRing R]
      (F : Pair (Fin n) → R), Supported T F → Normalized e F →
        ∀ d : Input (Fin n) K, d.data.1 ∈ A →
          sumTest F e addr τ code seed q d = if target e d then 1 else 0 := by
  obtain ⟨seed, q, hs⟩ := sound rounds he hr hc ht lo hi e addr ha hk
  refine ⟨seed,q,?_⟩
  intro R inst F hf hg d hd
  exact exact_at seed q d hf hg fun w ↦ hs _ _ rfl rfl hd

end Bounds

end SuperlinearMcsp.Records
