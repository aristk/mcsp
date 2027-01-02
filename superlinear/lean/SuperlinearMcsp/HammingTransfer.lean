/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.HammingSize
import SuperlinearMcsp.Corollary5

/-!
# The Hamming relaxation on the same shallow subcube
-/

noncomputable section

namespace SuperlinearMcsp.Main

open Research.B2 Filler Shallow AppB
open RowClass (limit Accepts)
open Claims (lam)

/-- Only tables far from every small circuit are required to be rejected. -/
def Approx {n : ℕ} (b : ℕ) (τ : ℝ) (X : Table n) :=
  ∃ Y : Table n, MCSP Y b ∧ hammingDist Y X ≤ ⌊τ*(2^n:ℕ)⌋₊

theorem hamming_parity :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ τ : ℝ, 0 < τ → τ < 1/2 → binEnt τ ≤ lam*m →
      ∀ (q : ℕ) (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
        Accepts idx V (limit n c) (lower n c) (pattern n c m) (ZeroAfter (span n c m))
          (Approx (upper n c m) τ) →
        lam/64*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((q+V.cost:ℕ):ℝ) := by
  obtain ⟨σ,hσ,B,N,h⟩ := counted_parity
  refine ⟨σ,(B:ℝ)+1,hσ,by positivity,N+64,?_⟩
  intro n hn c hc hc' m hm τ h₀ h₁ he q idx V hv
  obtain ⟨⟨u⟩,hb⟩ := h n (by omega) c m (lt_min hc (sub_pos.mpr hc'))
    (min_le_left _ _) (min_le_right _ _) (Claims.real_margin (by omega) hm)
  refine RowClass.apply_cover u (by omega) hb ?_ hv
  intro z hz
  have hh := hamming_size (by omega) z.large z.seven z.cap (z.many hz) z.low z.count h₀ h₁ he
  refine ⟨_,?_,fun X hX ↦ mem_approxSmallTables.mpr hX⟩
  unfold RowClass.volumeBits
  rw [← z.rows,← z.width,← z.tail]
  exact hh

/-- The entropy tolerance may vary with the table length. -/
theorem hamming :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ τ : ℝ, 0 < τ → τ < 1/2 → binEnt τ ≤ lam*m →
      ∀ (idx : Fin (2^n) ≃ Bits n) (C : Circuit (2^n)),
        (∀ X : Table n, small X (limit n c) (lower n c) → pattern n c m X →
          C.eval (fun i ↦ X (idx i)) = true) →
        (∀ X : Table n, ZeroAfter (span n c m) X → C.eval (fun i ↦ X (idx i)) = true →
          Approx (upper n c m) τ X) →
        lam/64*m*(2:ℝ)^n*(n:ℝ)^σ ≤ C.cost := by
  obtain ⟨σ,B,hσ,hB,N,h⟩ := hamming_parity
  refine ⟨σ,B,hσ,hB,N,?_⟩
  intro n hn c hc hc' m hm τ h₀ h₁ he idx C hy hno
  simpa only [zero_add] using h n hn c hc hc' hm τ h₀ h₁ he 0 idx C
    (RowClass.ordinary hy hno)

/-- Approximate inner computation and modular acceptance can be imposed together. -/
theorem hamming_witnesses :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ τ : ℝ, 0 < τ → τ < 1/2 → binEnt τ ≤ lam*m →
      ∀ (q r : ℕ) (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
        let A := fun X : Table n ↦ (Witness.accepted V (fun i ↦ X (idx i))).card
        (∀ X : Table n, small X (limit n c) (lower n c) → pattern n c m X → A X % 2^r ≠ 0) →
        (∀ X : Table n, ZeroAfter (span n c m) X → ¬ Approx (upper n c m) τ X → A X % 2^r = 0) →
        lam/1088*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((2^r*(V.cost+1) : ℕ) : ℝ) := by
  obtain ⟨σ,B,hσ,hB,N,h⟩ := hamming_parity
  refine ⟨σ,B,hσ,hB,N,?_⟩
  intro n hn c hc hc' m hm τ h₀ h₁ he q r idx V A hy hno
  obtain ⟨t,W,hw,hs⟩ := Witness.as_parity V r idx _ _ (Approx (upper n c m) τ) hy hno
  have hb := h n hn c hc hc' hm τ h₀ h₁ he t idx W hs
  have hh : ((t+W.cost : ℕ) : ℝ) ≤ 17*((2^r*(V.cost+1) : ℕ) : ℝ) := by exact_mod_cast hw
  linarith only [hb,hh]

end SuperlinearMcsp.Main
