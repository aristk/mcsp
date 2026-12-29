/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CommonLawNu
import DenseMcsp.CountRare

/-!
# Theorem 3 (a common distribution), proved

`rare_bound` gives `U(MCSP_s) ≤ α²`; `law_core_n` gives the distribution `ν` with the cell-mass
bound, over the layout chosen by `lay_exists`.
-/

namespace DenseMcsp

open Research.B2 Classical

/-- Theorem 3 of `dense-mcsp.tex`. -/
theorem commonLaw : CommonLaw := by
  intro n u σ hn hu huw hσ0 hσ1 hρ
  refine ⟨rare_bound n u σ hn hσ0 hσ1, ?_⟩
  obtain ⟨a₁, b₁, a₂, b₂, h⟩ := lay_exists hn hu huw
  exact law_core_n σ h hσ1 hρ

end DenseMcsp
