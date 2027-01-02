/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Main
import SuperlinearMcsp.ClassResult
import SuperlinearMcsp.ShallowSynthesis

/-!
# Corollary 4 with the sharp depth and simultaneous size and layout promises
-/

noncomputable section

namespace SuperlinearMcsp.Main

open Research.B2 Filler Shallow
open Claims (lam lam_pos)
open RowClass (limit ordinary)

set_option exponentiation.threshold 300

/-- Auxiliary witnesses are charged separately from the binary gates. -/
theorem shallow_parity : ∃ σ : ℝ, 0 < σ ∧ Shallow.Uniform σ := by
  obtain ⟨d,_,hd,_,hs,_,_⟩ := bounds
  exact ⟨(d:ℝ)⁻¹,by positivity,Shallow.transfer hd hs Shallow.synthesis⟩

/-- The row classes cost a factor logarithmic in n. Halving the sparse
exponent absorbs it, uniformly in the inner size threshold. -/
theorem counted_parity : ∃ σ : ℝ, 0 < σ ∧ RowClass.Uniform σ := by
  obtain ⟨d,_,hd,_,hs,_,_⟩ := bounds
  exact ⟨(2*(d:ℝ))⁻¹,by positivity,RowClass.uniform hd hs⟩

theorem sharp_parity : ∃ σ : ℝ, 0 < σ ∧ RowClass.Sharp σ := by
  obtain ⟨σ,hσ,h⟩ := counted_parity
  exact ⟨σ,hσ,h.sharp⟩

/-- It suffices to accept the intersection of the shallow tables and
the specified column-major permutation patterns with arbitrary fillers. -/
theorem corollary4_lists :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ (idx : Fin (2^n) ≃ Bits n) (C : Circuit (2^n)),
        (∀ X : Table n, small X (limit n c) (lower n c) → pattern n c m X →
          C.eval (fun i ↦ X (idx i)) = true) →
        (∀ X : Table n, ZeroAfter (span n c m) X →
          C.eval (fun i ↦ X (idx i)) = true → MCSP X (upper n c m)) →
        lam/64*m*(2:ℝ)^n*(n:ℝ)^σ ≤ C.cost := by
  obtain ⟨σ,hσ,B,N,h⟩ := sharp_parity
  refine ⟨σ,(B:ℝ)+1,hσ,by positivity,N+1,?_⟩
  intro n hn c hc hc' m hm idx C hy hn'
  simpa only [zero_add] using! h n (by omega) c m (lt_min hc (sub_pos.mpr hc'))
    (min_le_left _ _) (min_le_right _ _) (Claims.real_margin (by omega) hm)
    0 idx C (ordinary hy hn')

/-- The depth cap applies only to the required positive inputs.
The rejection threshold uses unrestricted binary circuit size. -/
theorem corollary4 :
    ∃ σ B : ℝ, 0 < σ ∧ 0 < B ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, 0 < c → c < 1 →
      let m := min c (1-c)
      let lam₀ : ℝ := 1/2^272
      B*(Real.log n/Real.log 2) ≤ m*n →
      ∀ (idx : Fin (2^n) ≃ Bits n) (C : Circuit (2^n)),
        (∀ X : Table n, (∃ D : Circuit n, D.eval = X ∧ depth D ≤ n+8 ∧
          D.cost ≤ ⌊c*(2:ℝ)^n/n⌋₊) → C.eval (fun i ↦ X (idx i)) = true) →
        (∀ X : Table n, C.eval (fun i ↦ X (idx i)) = true →
          MCSP X ⌊(c+lam₀*m)*(2:ℝ)^n/n⌋₊) →
        lam₀/128*m*(2:ℝ)^n*(n:ℝ)^σ ≤ C.cost := by
  obtain ⟨σ,hσ,B,N,h⟩ := shallow_parity
  refine ⟨σ,(B:ℝ)+1,hσ,by positivity,N+1,?_⟩
  intro n hn c hc hc' m _ hm idx C hy hn'
  have hv : Shallow.Solves (q := 0) idx C (lower n c) (upper n c m) (pattern n c m)
      (ZeroAfter (span n c m)) := RowClass.ordinary (D := n+8)
    (R := fun X ↦ MCSP X (upper n c m)) (P := pattern n c m) (Q := ZeroAfter (span n c m))
    (a := lower n c) (idx := idx) (C := C) (fun X hX _ ↦ hy X hX) (fun X _ ↦ hn' X)
  simpa only [zero_add] using! h n (by omega) c m (lt_min hc (sub_pos.mpr hc'))
    (min_le_left _ _) (min_le_right _ _) (Claims.real_margin (by omega) hm)
    0 idx C hv

/-- The explicit half-threshold family has no filler and a zero suffix
of exactly 3·2^(n−272) positions. -/
theorem corollary4_half :
    ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let r := Nat.clog 2 n
      let k := 2^(n-273-r)
      let w := (2^272-3)*2^r
      2*(k*w)+3*2^(n-272) = 2^n ∧
      ∀ (idx : Fin (2^n) ≃ Bits n) (C : Circuit (2^n)),
        (∀ X : Table n, small X (limit n (1/2)) (lower n (1/2)) → Lists k w 0 X →
          C.eval (fun i ↦ X (idx i)) = true) →
        (∀ X : Table n, ZeroAfter (2*(k*w)) X →
          C.eval (fun i ↦ X (idx i)) = true → MCSP X (upper n (1/2) (1/2))) →
        lam/128*(2:ℝ)^n*(n:ℝ)^σ ≤ C.cost := by
  obtain ⟨σ,hσ,B,N,h⟩ := sharp_parity
  obtain ⟨M,hm⟩ := Roots.margin B (by norm_num : (0:ℝ) < 1/2)
  obtain ⟨K,hk⟩ := Growth.polylog_absorbed 1 1 2 (by decide)
  refine ⟨σ,hσ,N+M+K+546,?_⟩
  intro n hn r k w
  have hr : Nat.clog 2 n ≤ n/2 := by
    apply Nat.clog_le_of_le_pow
    have := hk n (by omega)
    rw [one_mul,pow_one] at this
    omega
  obtain ⟨hk,hw,hf,hs⟩ := half_parameters (n := n) (by omega)
  refine ⟨hs,?_⟩
  intro idx C hy hn'
  have he : pattern n (1/2) (1/2) = Lists k w 0 (n := n) := by
    unfold pattern
    rw [hk,hw,hf]
  have hz : span n (1/2) (1/2) = 2*(k*w) := by
    rw [span,hk,hw,hf,add_zero]
  have hb := h n (by omega) (1/2) (1/2) (by norm_num) le_rfl (by norm_num)
    (hm n (by omega)) 0 idx C (ordinary (by rw [he]; exact hy) (by rw [hz]; exact hn'))
  rw [zero_add] at hb
  refine le_trans (le_of_eq ?_) hb
  ring

/-- A circuit on the unfixed input positions sees the zero extension
of its input in column-major order. -/
def extendZeros {L : ℕ} (n : ℕ) (u : Bits L) : Table n :=
  fun x ↦ if hx : (code n x).val < L then u ⟨_,hx⟩ else false

/-- The suffix can be physically omitted from the outer circuit. -/
theorem corollary4_prefix :
    ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let r := Nat.clog 2 n
      let k := 2^(n-273-r)
      let w := (2^272-3)*2^r
      let L := 2*(k*w)
      L + 3*2^(n-272) = 2^n ∧
      ∀ C : Circuit L,
        (∀ u, small (extendZeros n u) (limit n (1/2)) (lower n (1/2)) →
          Lists k w 0 (extendZeros n u) → C.eval u = true) →
        (∀ u, C.eval u = true → MCSP (extendZeros n u) (upper n (1/2) (1/2))) →
        lam/128*(2:ℝ)^n*(n:ℝ)^σ ≤ C.cost := by
  obtain ⟨σ,hσ,N,h⟩ := corollary4_half
  refine ⟨σ,hσ,N,?_⟩
  intro n hn r k w L
  obtain ⟨hL,hmain⟩ := h n hn
  refine ⟨hL,?_⟩
  intro C hy hno
  have hle : L ≤ 2^n := (Nat.le_add_right _ _).trans_eq hL
  let pin := fun i : Fin L ↦ Wire.input (Fin.castLE hle i)
  let take := fun (X : Table n) (i : Fin L) ↦ X ((code n).symm (Fin.castLE hle i))
  have lift (X : Table n) (hz : ZeroAfter L X) : extendZeros n (take X) = X := by
    funext x
    unfold extendZeros
    split
    · exact congrArg X ((code n).symm_apply_apply x)
    · rename_i hx
      exact (hz x (le_of_not_gt hx)).symm
  have eval (X : Table n) :
      (C.specialize pin).eval (fun i ↦ X ((code n).symm i)) = C.eval (take X) :=
    C.eval_specialize _ _
  refine le_trans (hmain (code n).symm (C.specialize pin) ?_ ?_)
    (by exact_mod_cast C.cost_specialize pin)
  · intro X hsize hpat
    have hz : ZeroAfter L X := by simpa only [L,two_mul,add_zero] using hpat.2
    rw [eval]
    exact hy _ ((lift X hz).symm ▸ hsize) ((lift X hz).symm ▸ hpat)
  · intro X hz ha
    rw [eval] at ha
    exact (lift X hz) ▸ hno _ ha

end SuperlinearMcsp.Main
