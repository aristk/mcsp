/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Corollary4
import SuperlinearMcsp.WitnessReduction

/-!
# Corollary 5 for arbitrary witness lengths and powers of two
-/

noncomputable section

namespace SuperlinearMcsp.Main

open Research.B2 Filler Shallow
open Claims (lam)
open RowClass (limit)

/-- The bound is uniform in the number of witness bits and in r.
It still applies when both promises are restricted as in Corollary 4. -/
theorem corollary5_lists :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ (q r : ℕ) (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
        let A := fun X : Table n ↦ (Witness.accepted V (fun i ↦ X (idx i))).card
        (∀ X : Table n, small X (limit n c) (lower n c) → pattern n c m X → A X % 2^r ≠ 0) →
        (∀ X : Table n, ZeroAfter (span n c m) X → ¬ MCSP X (upper n c m) → A X % 2^r = 0) →
        lam/1088*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((2^r*(V.cost+1) : ℕ) : ℝ) := by
  obtain ⟨σ,hσ,B,N,h⟩ := sharp_parity
  refine ⟨σ,(B:ℝ)+1,hσ,by positivity,N+1,?_⟩
  intro n hn c hc hc' m hm q r idx V A hy hno
  obtain ⟨t,W,hw,hs⟩ := Witness.as_parity V r idx _ _ (fun X ↦ MCSP X (upper n c m)) hy hno
  have hb := h n (by omega) c m (lt_min hc (sub_pos.mpr hc')) (min_le_left _ _)
    (min_le_right _ _) (Claims.real_margin (by omega) hm) t idx W hs
  have hc' : ((t+W.cost : ℕ) : ℝ) ≤ 17*((2^r*(V.cost+1) : ℕ) : ℝ) := by
    exact_mod_cast hw
  linarith only [hb,hc']

/-- The original unrestricted YES and NO promises. -/
theorem corollary5 :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ (q r : ℕ) (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
        let A := fun X : Table n ↦ (Witness.accepted V (fun i ↦ X (idx i))).card
        (∀ X : Table n, MCSP X (lower n c) → A X % 2^r ≠ 0) →
        (∀ X : Table n, ¬ MCSP X (upper n c m) → A X % 2^r = 0) →
        lam/1088*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((2^r*(V.cost+1) : ℕ) : ℝ) := by
  obtain ⟨σ,B,hσ,hB,N,h⟩ := corollary5_lists
  refine ⟨σ,B,hσ,hB,N,?_⟩
  intro n hn c hc hc' m hm q r idx V A hy hno
  apply h n hn c hc hc' hm q r idx V
  · intro X hsize _
    obtain ⟨C,he,_,hs⟩ := hsize
    exact hy X ⟨C,he,hs⟩
  · exact fun X _ ↦ hno X

/-- For ambiguity at most d the loss is at most linear in d, even if d varies.
Take the next power of two, which is at most 2d. -/
theorem bounded_ambiguity :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ (q d : ℕ) (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
        1 ≤ d →
        let A := fun X : Table n ↦ (Witness.accepted V (fun i ↦ X (idx i))).card
        (∀ X : Table n, small X (limit n c) (lower n c) → pattern n c m X → 0 < A X ∧ A X ≤ d) →
        (∀ X : Table n, ZeroAfter (span n c m) X → ¬ MCSP X (upper n c m) → A X = 0) →
        lam/2176*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((d*(V.cost+1) : ℕ) : ℝ) := by
  obtain ⟨σ,B,hσ,hB,N,h⟩ := corollary5_lists
  refine ⟨σ,B,hσ,hB,N,?_⟩
  intro n hn c hc hc' m hm q d idx V hd A hy hno
  have hp : d < 2^(d.log2+1) := Nat.lt_log2_self
  have hu : 2^(d.log2+1) ≤ 2*d := by
    have := Nat.log2_self_le (Nat.ne_of_gt hd)
    rw [pow_succ]
    omega
  have hb := h n hn c hc hc' hm q (d.log2+1) idx V (by
    intro X hs hx
    obtain ⟨hl,hh⟩ := hy X hs hx
    change A X % 2^(d.log2+1) ≠ 0
    rw [Nat.mod_eq_of_lt (hh.trans_lt hp)]
    exact hl.ne') (by
    intro X hz hx
    change A X % 2^(d.log2+1) = 0
    rw [hno X hz hx,Nat.zero_mod])
  have hg : ((2^(d.log2+1)*(V.cost+1) : ℕ) : ℝ) ≤ 2*((d*(V.cost+1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (V.cost+1) hu).trans_eq (Nat.mul_assoc ..)
  linarith only [hb,hg]

end SuperlinearMcsp.Main
