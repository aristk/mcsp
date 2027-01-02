/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CompileValue
import SuperlinearMcsp.Outer

/-!
# Keeping the exponent through both reductions

The two explicit hypotheses concern implementation cost in Sections
6–7 and the two-length argument in Sections 8–13. A successful finite
test fixes a numerical exponent without choosing the least such test.
The classical alternative uses the eventual value of the search.
-/

namespace SuperlinearMcsp.ScaleTransfer

open CompileValue Selection Trigger Claims

def Later := ∀ H₀, Admissible H₀ → Excludes (denominator H₀)

variable {C h₀ H₀ A : ℕ}

theorem large_log (n : ℕ) : ∃ M : ℕ, ∀ H, M ≤ H → n ≤ Nat.log2 H := by
  refine ⟨2^n,?_⟩
  intro H hH
  exact (Nat.le_log2 (lt_of_lt_of_le (Nat.two_pow_pos _) hH).ne').mpr hH

theorem no_first (none : ∀ H, ¬ Admissible H) : Excludes (2^41) := by
  obtain ⟨M,hM⟩ := large_log (2^50)
  refine ⟨M,?_⟩
  intro H hH htest
  refine none H ⟨hM H hH,?_⟩
  unfold cap Trigger.allowance
  rw [show (2:ℕ)^43 = 4*2^41 by decide]
  exact htest

theorem uniform_at (hc : Compiler C h₀) (hA : 0 < A) (he : Excludes A) :
    UniformAt (↑(8*A : ℕ) : ℝ)⁻¹ := by
  obtain ⟨_,hbound⟩ := Compiler.sparse hc hA he
  exact Outer.uniform_at (by omega) hbound

theorem witnessed (hc : Compiler C h₀) (hl : Later) (h : Admissible H₀) :
    UniformAt (↑(2^27*H₀ : ℕ) : ℝ)⁻¹ := by
  have hp : 0 < denominator H₀ := by
    have := h.1
    have := Nat.log2_le_self H₀
    unfold denominator
    omega
  rw [show 2^27*H₀ = 8*denominator H₀ by unfold denominator; omega]
  exact uniform_at hc hp (hl _ h)

theorem conditional (hc : Compiler C h₀) (hl : Later) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → sigmaDenominator j = d) ∧
      UniformAt (d : ℝ)⁻¹ ∧ FixedAt (d : ℝ)⁻¹ := by
  obtain ⟨d,N,hd,hstable,halt⟩ := stabilizes
  have h : UniformAt (d : ℝ)⁻¹ := by
    rcases halt with ⟨rfl,hn⟩ | ⟨H,hH,_,rfl⟩
    · rw [show (2:ℕ)^44 = 8*2^41 by decide]
      exact uniform_at hc (by decide : 0 < 2^41) (no_first hn)
    · exact witnessed hc hl hH
  exact ⟨d,N,hd,hstable,h,fixed_at h⟩

theorem main (hc : Compiler C h₀) (hl : Later) : Fixed := by
  obtain ⟨d,_,hd,_,_,h⟩ := conditional hc hl
  exact ⟨(d : ℝ)⁻¹,by positivity,h⟩

end SuperlinearMcsp.ScaleTransfer
