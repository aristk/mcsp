/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassTransfer
import SuperlinearMcsp.Threshold

/-!
# Applying the two promises to ordinary circuits and parity verifiers
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open Claims (lam lam_pos)

variable {n q : ℕ}

/-- An inner threshold test or any permitted relaxation of its NO side. -/
def Accepts (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)) (D a : ℕ)
    (P Q R : Table n → Prop) : Prop :=
  ∀ X : Table n,
    (small X D a → P X → parity V (fun i ↦ X (idx i)) = 1) ∧
    (Q X → parity V (fun i ↦ X (idx i)) ≠ 0 → R X)

theorem ordinary {idx : Fin (2^n) ≃ Bits n} {C : Circuit (2^n)}
    {D a : ℕ} {P Q R : Table n → Prop}
    (yes : ∀ X : Table n, small X D a → P X → C.eval (fun i ↦ X (idx i)) = true)
    (no : ∀ X : Table n, Q X → C.eval (fun i ↦ X (idx i)) = true → R X) :
    Accepts (q := 0) idx C D a P Q R := by
  intro X
  rw [parity_zero]
  constructor
  · intro hs hp
    rw [yes X hs hp]
    rfl
  · intro hq h
    apply no _ hq
    cases he : C.eval (fun i ↦ X (idx i))
    · exact (h (by rw [he]; rfl)).elim
    · rfl

/-- All information about the negative promise enters through the cardinality
of one permitted set on the zero-suffix subcube. -/
theorem apply_cover {c m σ : ℝ} (u : Shape n c m) (hn : 64 ≤ n)
    (bound : ∀ A : Finset (Table n), A.card ≤ 2^volumeBits n c m →
      ∀ q : ℕ, ∀ (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
        Covers idx V (limit n c) (lower n c) (pattern n c m) (ZeroAfter (span n c m)) A →
          lam/64*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((q+V.cost : ℕ) : ℝ))
    {idx : Fin (2^n) ≃ Bits n} {V : Circuit (2^n+q)}
    {R : Table n → Prop} (hc : Shape n c m → 64 ≤ n →
      ∃ A : Finset (Table n), A.card ≤ 2^volumeBits n c m ∧ ∀ X, R X → X ∈ A)
    (hv : Accepts idx V (limit n c) (lower n c) (pattern n c m) (ZeroAfter (span n c m)) R) :
    lam/64*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((q+V.cost : ℕ) : ℝ) := by
  obtain ⟨A,hA,hR⟩ := hc u hn
  exact bound A hA q idx V fun X ↦ ⟨(hv X).1,fun hz hy ↦ hR X ((hv X).2 hz hy)⟩

/-- The parity statement for the two simultaneous promises. -/
def Sharp (σ : ℝ) : Prop :=
  ∃ B N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c m : ℝ,
    0 < m → m ≤ c → m ≤ 1-c → (B : ℝ)*n.log2 ≤ m*n →
    ∀ q : ℕ, ∀ (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
      Accepts idx V (limit n c) (lower n c) (pattern n c m) (ZeroAfter (span n c m))
        (fun X ↦ MCSP X (upper n c m)) →
          lam/64*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((q+V.cost : ℕ) : ℝ)

theorem Uniform.sharp {σ : ℝ} (h : Uniform σ) : Sharp σ := by
  classical
  obtain ⟨B,N,h⟩ := h
  refine ⟨B,N+64,?_⟩
  intro n hn c m hm hmc hm' hmargin q idx V hv
  obtain ⟨⟨u⟩,hb⟩ := h n (by omega) c m hm hmc hm' hmargin
  exact apply_cover u (by omega) hb (fun z hz ↦
    ⟨_,z.exact_count (by omega),fun X hX ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX⟩⟩) hv

end SuperlinearMcsp.RowClass
