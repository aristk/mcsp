/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRecordsCompiler
import SuperlinearMcsp.Threshold
import SuperlinearMcsp.Endpoint
import SuperlinearMcsp.SparseStatement

/-!
# A superlinear lower bound for the minimum circuit size problem
-/

noncomputable section

namespace SuperlinearMcsp.Main

open Research.B2 WordBlock
open scoped Classical

/-- A single finite-branching program evaluates the repeated graphs within
the uniform time, storage and description bounds used in the diagonal argument. -/
theorem evaluator : WordBlock.Evaluator :=
  VM.evaluator (VM.Records.compile VM.Records.compiler)

/-- One limiting denominator works for the parity version of Lemma 2 and
for the uniform and fixed-fraction MCSP bounds. -/
theorem bounds :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → Selection.sigmaDenominator j = d) ∧
      ParityProbe.Conclusions d :=
  WordBlock.diagonal ProgramRealization.realization evaluator

theorem parity : ∃ σ : ℝ, 0 < σ ∧ ParityProbe.SparseAt σ := by
  obtain ⟨d,_,hd,_,h,_,_⟩ := bounds
  exact ⟨(d : ℝ)⁻¹,by positivity,h⟩

/-- Lemma 2 in list notation, with the coefficient of the lower bound equal to one. -/
theorem lemma2 :
    ∃ σ : ℝ, 0 < σ ∧ ∃ h₀ : ℕ, ∀ h k w : ℕ, h₀ ≤ h → k = 2^h → 2^267*h ≤ w →
      ∀ R : Finset (ParityProbe.Words k w × ParityProbe.Words k w),
        (∀ x y, (∃ π : Equiv.Perm (Fin k), ∀ i, x i = y (π i)) → (x,y) ∈ R) →
        (R.card : ℝ) ≤ (2 : ℝ)^((1+1/2^264 : ℝ)*(k*w)) →
        ∀ p : ParityProbe (k*w), (∀ z, p.score z = if ParityProbe.lists k w z ∈ R then 1 else 0) →
          (k : ℝ) * (h : ℝ)^(1+σ) ≤ ((p.cost + k*w : ℕ) : ℝ) := by
  obtain ⟨σ,hs,H,hH⟩ := parity
  refine ⟨σ,hs,max 264 H,?_⟩
  intro h k w hh hk hw R hp hr p ht
  exact hH h k w (by omega) hk hw p (ParityProbe.admits_relation (by omega) hk R hp hr p ht)

theorem sparse : Claims.Sparse := by
  obtain ⟨_,hs,h⟩ := parity
  exact h.ordinary_sparse hs

theorem uniform : Claims.Uniform := by
  obtain ⟨d,_,hd,_,_,h,_⟩ := bounds
  exact ⟨(d : ℝ)⁻¹,by positivity,h⟩

theorem fixed : Claims.Fixed := Claims.fixed uniform

theorem near : Endpoint.Near := Endpoint.near uniform

/-- Theorem 1 with the real binary logarithm, the two floor thresholds
and all index conventions. The coefficient is λ / 32. -/
theorem theorem1 :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      let lam : ℝ := 1 / 2^272
      B * (Real.log n / Real.log 2) ≤ m * n →
      ∀ (idx : Fin (2^n) ≃ (Fin n → Bool)) (outer : Circuit (2^n)),
        Tables.SolvesGap idx outer ⌊c * (2 : ℝ)^n / n⌋₊ ⌊(c + lam*m) * (2 : ℝ)^n / n⌋₊ →
        lam / 32 * m * (2 : ℝ)^n * (n : ℝ)^σ ≤ outer.cost := by
  obtain ⟨σ,hσ,B,N,h⟩ := uniform
  refine ⟨σ,(B : ℝ)+1,hσ,by positivity,N+1,?_⟩
  intro n hn c hc hc' m _ hmargin
  exact h n (by omega) c m (lt_min hc (sub_pos.mpr hc')) (min_le_left _ _)
    (min_le_right _ _) (Claims.real_margin (by omega) hmargin)

/-- The single-output function on the first page. The only inputs to
the outer circuit are the truth table bits. -/
theorem exact_half :
    ∃ σ A : ℝ, 0 < σ ∧ 0 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (idx : Fin (2^n) ≃ (Fin n → Bool)) (outer : Circuit (2^n)),
        (∀ X : Table n, outer.eval (fun i ↦ X (idx i)) = true ↔ MCSP X (2^n / (2*n))) →
        A * (2 : ℝ)^n * (n : ℝ)^σ ≤ outer.cost := by
  obtain ⟨σ,hσ,h⟩ := fixed
  obtain ⟨A,hA,N,hN⟩ := h (1/2) (by norm_num) (by norm_num)
  refine ⟨σ,A,hσ,hA,N+1,?_⟩
  intro n hn idx outer hs
  apply hN n (by omega) idx outer
  rw [show min (1/2 : ℝ) (1-1/2) = 1/2 by norm_num]
  exact Claims.solves_middle (by omega) hs

/-- Ordinary MCSP with an additional threshold field, for any encoding of that field. -/
theorem mcsp :
    ∃ σ A : ℝ, 0 < σ ∧ 0 < A ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ b : ℕ,
      ∀ (idx : Fin (2^n) ≃ (Fin n → Bool)) (enc : ℕ → Fin b → Bool) (outer : Circuit (2^n+b)),
        (∀ (X : Table n) (s : ℕ), s ≤ 2^n →
          (outer.eval (Fin.append (fun i ↦ X (idx i)) (enc s)) = true ↔ MCSP X s)) →
        A * (2 : ℝ)^n * (n : ℝ)^σ ≤ outer.cost := by
  obtain ⟨σ,A,hσ,hA,N,h⟩ := exact_half
  refine ⟨σ,A,hσ,hA,N,?_⟩
  intro n hn b idx enc outer ho
  let s := 2^n/(2*n)
  let pin : Fin (2^n+b) → Wire (2^n) := Fin.append Wire.input (fun i ↦ .const (enc s i))
  refine le_trans (h n hn idx (outer.specialize pin) ?_)
    (by exact_mod_cast outer.cost_specialize pin)
  intro X
  rw [Circuit.eval_specialize]
  have he : (fun i ↦ Wire.eval (fun j ↦ X (idx j)) (pin i)) =
      Fin.append (fun j ↦ X (idx j)) (enc s) := by
    funext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
    · simp only [pin,Fin.append_left,Wire.eval]
    · simp only [pin,Fin.append_right,Wire.eval]
  rw [he]
  exact ho X s (Nat.div_le_self _ _)

end SuperlinearMcsp.Main
