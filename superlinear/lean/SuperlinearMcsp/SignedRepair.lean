/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Signed repair by bounded subsets

Alternating signs cancel every nonempty error set. A finite weighted sum over
witnesses therefore keeps exactly the unique perfect witness, when it exists.
-/

open scoped BigOperators

namespace SuperlinearMcsp.SignedRepair

variable {I R : Type*} [DecidableEq I] [CommRing R]

/-- The alternating sum over all subsets of an error set. -/
def alternatingPowersetSum (E : Finset I) : R :=
  ∑ J ∈ E.powerset, (-1 : R) ^ J.card

theorem alternatingPowersetSum_eq (E : Finset I) :
    alternatingPowersetSum (R := R) E = if E = ∅ then 1 else 0 := by
  classical
  have hprod : ∏ i ∈ E, ((-1 : R) + 1) = alternatingPowersetSum (R := R) E := by
    rw [Finset.prod_add]
    unfold alternatingPowersetSum
    apply Finset.sum_congr rfl
    intro J hJ
    simp [Finset.prod_const]
  rw [← hprod]
  by_cases hE : E = ∅
  · simp [hE]
  · have hcard : E.card ≠ 0 := mt Finset.card_eq_zero.mp hE
    simp [hE, Finset.prod_const, hcard]

/-- All possible marked subsets of size at most `b` on a finite record set. -/
def boundedMarkers (b : Nat) [Fintype I] : Finset (Finset I) :=
  (Finset.univ : Finset (Finset I)).filter fun J ↦ J.card ≤ b

/-- A marker contributes its sign exactly when it is a subset of the failed records. -/
def markedFailureSum (b : Nat) [Fintype I] (E : Finset I) : R :=
  ∑ J ∈ (boundedMarkers (I := I) b).filter fun J ↦ J ⊆ E, (-1 : R) ^ J.card

theorem markedFailureSum_eq (b : Nat) [Fintype I] (E : Finset I)
    (hE : E.card ≤ b) :
    markedFailureSum (R := R) b E = if E = ∅ then 1 else 0 := by
  classical
  have hFilter :
      (boundedMarkers (I := I) b).filter (fun J ↦ J ⊆ E) = E.powerset := by
    ext J
    simp only [boundedMarkers, Finset.mem_filter, Finset.mem_univ, Finset.mem_powerset, true_and]
    constructor
    · exact And.right
    · intro hJ
      exact ⟨(Finset.card_le_card hJ).trans hE, hJ⟩
  calc
    markedFailureSum (R := R) b E = alternatingPowersetSum (R := R) E := by
      unfold markedFailureSum
      rw [hFilter]
      rfl
    _ = if E = ∅ then 1 else 0 := alternatingPowersetSum_eq E

/-- A scalar weight is preserved on the empty error set and canceled otherwise. -/
theorem weightedMarkedFailureSum_eq (b : Nat) [Fintype I] (E : Finset I) (A : R)
    (hE : E.card ≤ b) :
    A * markedFailureSum (R := R) b E = if E = ∅ then A else 0 := by
  rw [markedFailureSum_eq b E hE]
  by_cases hEmpty : E = ∅ <;> simp [hEmpty]

/-- If large-error witnesses have weight zero and perfect ones weight one, the
weighted marked sum is the indicator of an empty error set. -/
theorem weightedMarkedFailureSum_eq_indicator (b : Nat) [Fintype I] (E : Finset I) (A : R)
    (perfect_weight : E = ∅ → A = 1) (large_error_zero : b < E.card → A = 0) :
    A * markedFailureSum (R := R) b E = if E = ∅ then 1 else 0 := by
  by_cases hBound : E.card ≤ b
  · rw [weightedMarkedFailureSum_eq b E A hBound]
    by_cases hEmpty : E = ∅
    · simp [hEmpty, perfect_weight hEmpty]
    · simp [hEmpty]
  · have hLarge : b < E.card := Nat.lt_of_not_ge hBound
    have hNotEmpty : E ≠ ∅ := by
      intro hEmpty
      simp [hEmpty] at hLarge
    rw [large_error_zero hLarge]
    simp [hNotEmpty]

/-- Exact weighted repair for a finite set of supplied witnesses.

`weight` is one on perfect witnesses and zero whenever the accepted witness has
more than `b` failed records. The target holds exactly when a perfect witness
exists, and there is at most one such witness.
-/
theorem exactWeightedRepair {W : Type*} [Fintype W] [DecidableEq W] [Fintype I]
    (b : Nat) (E : W → Finset I) (weight : W → R) (target : Prop) [Decidable target]
    (target_iff_perfect : target ↔ ∃ w, E w = ∅)
    (perfect_weight : ∀ w, E w = ∅ → weight w = 1)
    (large_error_zero : ∀ w, b < (E w).card → weight w = 0)
    (perfect_unique : ∀ w₁ w₂, E w₁ = ∅ → E w₂ = ∅ → w₁ = w₂) :
    (∑ w, weight w * markedFailureSum (R := R) b (E w)) =
      if target then 1 else 0 := by
  classical
  have hterm (w : W) :
      weight w * markedFailureSum (R := R) b (E w) =
        if E w = ∅ then (1 : R) else 0 := by
    exact weightedMarkedFailureSum_eq_indicator b (E w) (weight w)
      (perfect_weight w) (large_error_zero w)
  simp_rw [hterm]
  by_cases hTarget : target
  · obtain ⟨w₀, hw₀⟩ := target_iff_perfect.mp hTarget
    have hUnique : ∀ w, E w = ∅ → w = w₀ := fun w hw ↦ perfect_unique w w₀ hw hw₀
    have hIff (w : W) : E w = ∅ ↔ w = w₀ := ⟨hUnique w, fun h ↦ by simpa [h] using hw₀⟩
    simp [hTarget, hIff]
  · have hNoPerfect : ∀ w, E w ≠ ∅ := by
      intro w hw
      exact hTarget (target_iff_perfect.mpr ⟨w, hw⟩)
    simp [hTarget, hNoPerfect]

end SuperlinearMcsp.SignedRepair
