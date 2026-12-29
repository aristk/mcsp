/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.TableStore
import DenseMcsp.Pushforward

set_option linter.unusedSectionVars false

/-!
# The table of a draw has a small circuit (§5.4)

The address `x` of `n = m + g'` bits is split into the column `j` (first `m` bits, as a bit vector)
and the row address `v` (last `g'` bits, as an element of `𝔽₂^{g'}`). `tabOf` of a draw
`(h, ξ, Y)` is computed by `table_store`.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank Research.MultiLookup
open scoped Classical

/-- Address split: columns are bit vectors, rows are `𝔽₂`-vectors. -/
def adrEquiv (m g' : ℕ) : Bits (m + g') ≃ (Fin m → Bool) × (Fin g' → ZMod 2) where
  toFun x := (fun i => x (Fin.castAdd g' i), fun t => val (x (Fin.natAdd m t)))
  invFun p := Fin.append p.1 (fun t => decide (p.2 t = 1))
  left_inv x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [Fin.append_left]
    · have hb : ∀ b : Bool, decide (val b = 1) = b := by decide
      simp only [Fin.append_right]
      exact hb _
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i; simp [Fin.append_left]
    · funext t
      simp [Fin.append_right, val_decide_one]

theorem adrEquiv_apply (m g' : ℕ) (x : Bits (m + g')) :
    adrEquiv m g' x = ((fun i => x (Fin.castAdd g' i)), fun t => val (x (Fin.natAdd m t))) := rfl

section Tab

variable {a₁ b₁ a₂ b₂ p t N B : ℕ} {Ξ : Type} [Fintype Ξ] [DecidableEq Ξ] [Inhabited Ξ]
  (enc : Ξ → Fin p → ZMod 2)

/-- The seed and data bits of a row, as a vector of bits. -/
def rowBits (ξ : Fin p → ZMod 2) (y : Fin t → ZMod 2) : Fin (p + t) → Bool :=
  Fin.append (fun i => decide (ξ i = 1)) (fun i => decide (y i = 1))

theorem val_rowBits (ξ : Fin p → ZMod 2) (y : Fin t → ZMod 2) :
    (fun cc => val (rowBits ξ y cc)) = Fin.append ξ y := by
  funext cc
  refine Fin.addCases (fun j => ?_) (fun j => ?_) cc
  · simp [rowBits, Fin.append_left, val_decide_one]
  · simp [rowBits, Fin.append_right, val_decide_one]

theorem tab_eq (eN : (Fin (a₁ + b₁) → Bool) ≃ Fin N) (e : (Fin (a₂ + b₂) → ZMod 2) ≃ Fin B)
    (Am : Ξ → (Fin t → ZMod 2) →ₗ[ZMod 2] ((Fin (a₁ + b₁) → Bool) → ZMod 2))
    (Pm : (Fin (p + t) → ZMod 2) → (Fin N → ZMod 2))
    (hPm : ∀ ξ y, Pm (Fin.append (enc ξ) y) = fun i => Am ξ y (eN.symm i))
    (ω : ((Fin (a₁ + b₁) → Bool) → (Fin (a₂ + b₂) → ZMod 2)) × (Fin B → Ξ) ×
      (Fin B → (Fin t → ZMod 2))) :
    tabOf (adrEquiv (a₁ + b₁) (a₂ + b₂)) e Am ω =
      fun x : Bits ((a₁ + b₁) + (a₂ + b₂)) =>
        decide (Pm (fun cc => val ((fun rb : Fin (a₂ + b₂) → Bool =>
            rowBits (enc (ω.2.1 (e (fun t' => val (rb t'))))) (ω.2.2 (e (fun t' => val (rb t'))))) (fun t' =>
              (x (Fin.natAdd (a₁ + b₁) t') ^^
                (fun jb : Fin (a₁ + b₁) → Bool => fun t'' => decide (ω.1 jb t'' = 1))
                  (fun i => x (Fin.castAdd (a₂ + b₂) i)) t')) cc))
          (eN (fun i => x (Fin.castAdd (a₂ + b₂) i))) = 1) := by
  funext x
  simp only [tabOf, adrEquiv_apply, tableX, rowOf]
  have hz : (fun t' => val (x (Fin.natAdd (a₁ + b₁) t') ^^
      decide (ω.1 (fun i => x (Fin.castAdd (a₂ + b₂) i)) t' = 1))) =
      (fun t => val (x (Fin.natAdd (a₁ + b₁) t))) + ω.1 (fun i => x (Fin.castAdd (a₂ + b₂) i)) := by
    funext t'
    simp [val_xor, val_decide_one]
  simp only [hz, val_rowBits, hPm, Equiv.symm_apply_apply]
  exact decide_eq_decide.mpr Iff.rfl

theorem tab_mcsp {g₁ l₁ g₂ l₂ c : ℕ}
    (eN : (Fin (a₁ + b₁) → Bool) ≃ Fin N) (e : (Fin (a₂ + b₂) → ZMod 2) ≃ Fin B)
    (Am : Ξ → (Fin t → ZMod 2) →ₗ[ZMod 2] ((Fin (a₁ + b₁) → Bool) → ZMod 2))
    (Pm : (Fin (p + t) → ZMod 2) → (Fin N → ZMod 2))
    (hPm : ∀ ξ y, Pm (Fin.append (enc ξ) y) = fun i => Am ξ y (eN.symm i)) (hc : StoreCost Pm c)
    (room₁ : 2 ^ b₁ ≤ (g₁ + 1) * l₁) (room₂ : 2 ^ b₂ ≤ (g₂ + 1) * l₂)
    (ω : ((Fin (a₁ + b₁) → Bool) → (Fin (a₂ + b₂) → ZMod 2)) × (Fin B → Ξ) ×
      (Fin B → (Fin t → ZMod 2))) :
    MCSP (tabOf (adrEquiv (a₁ + b₁) (a₂ + b₂)) e Am ω)
      ((2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ l₁ + (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) +
        (a₂ + b₂) +
        (2 * 2 ^ a₂ + 2 * 2 ^ b₂ + (g₂ + 1) * 2 ^ l₂ + (p + t) * (2 ^ a₂ * (g₂ + 1) + 2 ^ a₂)) + c +
        (2 * 2 ^ (a₁ + b₁) + N + N)) := by
  rw [tab_eq enc eN e Am Pm hPm ω]
  exact table_store eN (fun jb t'' => decide (ω.1 jb t'' = 1))
    (fun rb => rowBits (enc (ω.2.1 (e (fun t' => val (rb t'))))) (ω.2.2 (e (fun t' => val (rb t')))))
    Pm hc room₁ room₂

end Tab

end DenseMcsp
