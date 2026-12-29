/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Model

/-!
# Statements of Theorems 2 and 3 of `dense-mcsp.tex`

`ExposeFinal` proves `ExactTree` and `CommonLawProof` proves `CommonLaw`.
The sharper first bound of Theorem 1 uses `WideLaw` from `ThresholdWide`.

* `ExactTree` is Theorem 2 (exact affine tree): every circuit of `g` gates on `N ≥ 1` inputs
  has a fair affine decision tree computing it at every point whose depth `L` satisfies
  `U[L > h] ≤ exp(-((9h - 6N - g)₊)² / (18h))` for every integer `h > 0`. The paper's
  polynomial-time construction is not part of the statement.
* `CommonLaw` is Theorem 3 (a common distribution), with the parameters of `eq:lawpars`:
  `s = ⌊σD/n⌋`, `ρ = σ - (3w+5)/n - 8θ`, `α = 2^(-D/(2^(23u+16) n))`, `θ = 2^(-u)`,
  `w = ⌈log₂ n⌉`, `D = 2^n`.
-/

namespace DenseMcsp

open Research.B2

/-- Theorem 2 of `dense-mcsp.tex` (exact affine tree). -/
def ExactTree : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ T : Circuit N,
    ∃ t : Tree (Fin N), t.Fair [] ∧ (∀ X, t.eval X = T.eval X) ∧
      ∀ h : ℕ, 0 < h →
        U (fun X => h < t.depth X) ≤
          Real.exp (-((max (9 * (h : ℝ) - 6 * N - T.cost) 0) ^ 2 / (18 * h)))

/-- `w = ⌈log₂ n⌉`. -/
def wOf (n : ℕ) : ℕ := Nat.clog 2 n

/-- `θ = 2^(-u)`. -/
noncomputable def theta (u : ℕ) : ℝ := 1 / 2 ^ u

/-- The inner size bound `s = ⌊σD/n⌋`. -/
noncomputable def sOf (n : ℕ) (σ : ℝ) : ℕ := ⌊σ * 2 ^ n / n⌋₊

/-- `ρ = σ - (3w+5)/n - 8θ`. -/
noncomputable def rho (n u : ℕ) (σ : ℝ) : ℝ := σ - (3 * wOf n + 5) / n - 8 * theta u

/-- `α = 2^(-D/(2^(23u+16) n))`. -/
noncomputable def alpha (n u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n)))

/-- Theorem 3 of `dense-mcsp.tex` (a common distribution). Cells of codimension at most `ρD`
    are the solution sets of systems of at most `ρD` affine equations. -/
def CommonLaw : Prop :=
  ∀ (n u : ℕ) (σ : ℝ), 2 ^ 128 ≤ n → 40 ≤ u → u ≤ wOf n → 0 < σ → σ ≤ 1 →
    0 < rho n u σ →
    U (fun x : Table n => MCSP x (sOf n σ)) ≤ alpha n u ^ 2 ∧
    ∃ ν : Table n → ℝ, (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧
      (∀ x, 0 < ν x → MCSP x (sOf n σ)) ∧
      ∀ E : System (Bits n), (E.length : ℝ) ≤ rho n u σ * 2 ^ n →
        (1 - alpha n u) * U (InCell E) ≤ mass ν (InCell E)

end DenseMcsp
