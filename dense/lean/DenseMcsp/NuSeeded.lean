/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.TabCircuit

set_option linter.unusedSectionVars false

/-!
# The distribution ν from a seeded condenser (assembly of §5)

`nu_of_parts` together with `tab_mcsp`: if the seeded map `Am` is a condenser and has a small XOR
program `Pm`, there is a distribution supported on tables of circuit size at most `s` that is
`α`-close to uniform on every cell of codimension at most `q0`.
-/

namespace DenseMcsp

open Research.B2

section

variable {a₁ b₁ a₂ b₂ p t N B : ℕ} {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ] [Inhabited Ξ]
  (enc : Ξ → Fin p → ZMod 2)

theorem mcsp_mono {m : ℕ} {f : Table m} {s s' : ℕ} (h : MCSP f s) (hs : s ≤ s') : MCSP f s' := by
  obtain ⟨c, hc, hcost⟩ := h
  exact ⟨c, hc, hcost.trans hs⟩

theorem nu_from_seeded {g₁ l₁ g₂ l₂ c : ℕ}
    (eN : (Fin (a₁ + b₁) → Bool) ≃ Fin N) (e : (Fin (a₂ + b₂) → ZMod 2) ≃ Fin B)
    (Am : Ξ → (Fin t → ZMod 2) →ₗ[ZMod 2] ((Fin (a₁ + b₁) → Bool) → ZMod 2))
    (Pm : (Fin (p + t) → ZMod 2) → (Fin N → ZMod 2))
    (hPm : ∀ ξ y, Pm (Fin.append (enc ξ) y) = fun i => Am ξ y (eN.symm i)) (hc : StoreCost Pm c)
    (room₁ : 2 ^ b₁ ≤ (g₁ + 1) * l₁) (room₂ : 2 ^ b₂ ≤ (g₂ + 1) * l₂)
    (s : ℕ) (hs : (2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ l₁ + (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) +
        (a₂ + b₂) +
        (2 * 2 ^ a₂ + 2 * 2 ^ b₂ + (g₂ + 1) * 2 ^ l₂ + (p + t) * (2 ^ a₂ * (g₂ + 1) + 2 ^ a₂)) + c +
        (2 * 2 ^ (a₁ + b₁) + N + N) ≤ s)
    (R q0 : ℕ) (εd ε α : ℝ) (hεd : 0 ≤ εd) (hε : 0 ≤ ε)
    (hR : (q0 : ℝ) / 2 ^ (a₂ + b₂) + εd ≤ R + 1) (hcond : CondenserProp Am R ε)
    (hα : (2 : ℝ) ^ (a₂ + b₂) * Real.exp (-2 * εd ^ 2 / 2 ^ (a₁ + b₁)) + B * ε ≤ α) :
    ∃ ν : Table ((a₁ + b₁) + (a₂ + b₂)) → ℝ, (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧
      (∀ x, 0 < ν x → MCSP x s) ∧
      ∀ E : System (Bits ((a₁ + b₁) + (a₂ + b₂))), E.length ≤ q0 →
        (1 - α) * U (InCell E) ≤ mass ν (InCell E) := by
  let : MeasurableSpace (Fin (a₂ + b₂) → ZMod 2) := ⊤
  have : DiscreteMeasurableSpace (Fin (a₂ + b₂) → ZMod 2) := ⟨fun _ => trivial⟩
  have hcG : (Fintype.card (Fin (a₂ + b₂) → ZMod 2) : ℝ) = 2 ^ (a₂ + b₂) := by simp
  have hcC : (Fintype.card (Fin (a₁ + b₁) → Bool) : ℝ) = 2 ^ (a₁ + b₁) := by simp
  refine nu_of_parts (adrEquiv (a₁ + b₁) (a₂ + b₂)) e Am s (fun ω => ?_) R q0 εd ε α hεd hε
    (by rw [hcG]; exact hR) hcond (by rw [hcG, hcC]; exact hα)
  exact mcsp_mono (tab_mcsp enc eN e Am Pm hPm hc room₁ room₂ ω) hs

end

end DenseMcsp
