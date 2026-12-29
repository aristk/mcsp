/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.NuSeeded
import DenseMcsp.TableStoreWide

set_option linter.unusedSectionVars false

/-!
# The distribution ν from a seeded condenser, with an abstract row lookup

The same as `nu_from_seeded`, but the lookup of the row data is a hypothesis with its own cost
`rowCost` (the wide lookup of §sec:wide).
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank

namespace Tab

section

variable {a₁ b₁ a₂ b₂ p t N B : ℕ} {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ] [Inhabited Ξ]
  (enc : Ξ → Fin p → ZMod 2)

/-- The row data of a draw, as a function of the row address bits. -/
def rowFn (e : (Fin (a₂ + b₂) → ZMod 2) ≃ Fin B)
    (ω : ((Fin (a₁ + b₁) → Bool) → (Fin (a₂ + b₂) → ZMod 2)) × (Fin B → Ξ) ×
      (Fin B → (Fin t → ZMod 2))) :
    (Fin (a₂ + b₂) → Bool) → Fin (p + t) → Bool :=
  fun rb => rowBits (enc (ω.2.1 (e (fun t' => val (rb t'))))) (ω.2.2 (e (fun t' => val (rb t'))))

theorem tab_mcsp_wide {g₁ l₁ c rowCost : ℕ}
    (eN : (Fin (a₁ + b₁) → Bool) ≃ Fin N) (e : (Fin (a₂ + b₂) → ZMod 2) ≃ Fin B)
    (Am : Ξ → (Fin t → ZMod 2) →ₗ[ZMod 2] ((Fin (a₁ + b₁) → Bool) → ZMod 2))
    (Pm : (Fin (p + t) → ZMod 2) → (Fin N → ZMod 2))
    (hPm : ∀ ξ y, Pm (Fin.append (enc ξ) y) = fun i => Am ξ y (eN.symm i)) (hc : StoreCost Pm c)
    (room₁ : 2 ^ b₁ ≤ (g₁ + 1) * l₁)
    (ω : ((Fin (a₁ + b₁) → Bool) → (Fin (a₂ + b₂) → ZMod 2)) × (Fin B → Ξ) ×
      (Fin B → (Fin t → ZMod 2)))
    (hrow : ∀ {A : Set (Table ((a₁ + b₁) + (a₂ + b₂)))} {k : ℕ}, Store A k →
      ∀ rt : Fin (a₂ + b₂) → Table ((a₁ + b₁) + (a₂ + b₂)), (∀ i, rt i ∈ A) →
        Store (Set.range (fun (j : Fin (p + t)) (x : Bits ((a₁ + b₁) + (a₂ + b₂))) =>
          rowFn enc e ω (fun i => rt i x) j) ∪ A) (k + rowCost)) :
    MCSP (tabOf (adrEquiv (a₁ + b₁) (a₂ + b₂)) e Am ω)
      ((2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ l₁ + (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) +
        (a₂ + b₂) + rowCost + c + (2 * 2 ^ (a₁ + b₁) + N + N)) := by
  rw [tab_eq enc eN e Am Pm hPm ω]
  exact table_store_wide eN (fun jb t'' => decide (ω.1 jb t'' = 1))
    (fun rb => rowBits (enc (ω.2.1 (e (fun t' => val (rb t'))))) (ω.2.2 (e (fun t' => val (rb t')))))
    Pm hc room₁ hrow

end

end Tab

section

variable {a₁ b₁ a₂ b₂ p t N B : ℕ} {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ] [Inhabited Ξ]
  (enc : Ξ → Fin p → ZMod 2)

theorem nu_from_seeded_wide {g₁ l₁ c rowCost : ℕ}
    (eN : (Fin (a₁ + b₁) → Bool) ≃ Fin N) (e : (Fin (a₂ + b₂) → ZMod 2) ≃ Fin B)
    (Am : Ξ → (Fin t → ZMod 2) →ₗ[ZMod 2] ((Fin (a₁ + b₁) → Bool) → ZMod 2))
    (Pm : (Fin (p + t) → ZMod 2) → (Fin N → ZMod 2))
    (hPm : ∀ ξ y, Pm (Fin.append (enc ξ) y) = fun i => Am ξ y (eN.symm i)) (hc : StoreCost Pm c)
    (room₁ : 2 ^ b₁ ≤ (g₁ + 1) * l₁)
    (hrow : ∀ (ω : ((Fin (a₁ + b₁) → Bool) → (Fin (a₂ + b₂) → ZMod 2)) × (Fin B → Ξ) ×
        (Fin B → (Fin t → ZMod 2))) {A : Set (Table ((a₁ + b₁) + (a₂ + b₂)))} {k : ℕ},
      Store A k → ∀ rt : Fin (a₂ + b₂) → Table ((a₁ + b₁) + (a₂ + b₂)), (∀ i, rt i ∈ A) →
        Store (Set.range (fun (j : Fin (p + t)) (x : Bits ((a₁ + b₁) + (a₂ + b₂))) =>
          Tab.rowFn enc e ω (fun i => rt i x) j) ∪ A) (k + rowCost))
    (s : ℕ) (hs : (2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ l₁ +
        (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) + (a₂ + b₂) + rowCost + c +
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
  exact mcsp_mono (Tab.tab_mcsp_wide enc eN e Am Pm hPm hc room₁ ω (fun h rt hrt => hrow ω h rt hrt)) hs

end

end DenseMcsp
