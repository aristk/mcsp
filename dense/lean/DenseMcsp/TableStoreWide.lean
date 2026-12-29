/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.LookupBits

set_option linter.unusedSectionVars false

/-!
# The circuit of one table with an abstract row lookup

Address `x = (j-bits, v-bits)`. Retrieve the shift `sh j` (a lookup), form the row address
`v ⊕ sh j`, retrieve the row data `row (v ⊕ sh j)` (a second lookup), apply the XOR program `Pm`
to it, and select the column `j`.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank Research.MultiLookup
open scoped Classical

theorem table_store_wide {a₁ b₁ a₂ b₂ w' N g₁ l₁ c rowCost : ℕ}
    (eN : (Fin (a₁ + b₁) → Bool) ≃ Fin N)
    (sh : (Fin (a₁ + b₁) → Bool) → Fin (a₂ + b₂) → Bool)
    (row : (Fin (a₂ + b₂) → Bool) → Fin w' → Bool)
    (Pm : (Fin w' → ZMod 2) → (Fin N → ZMod 2)) (hPm : StoreCost Pm c)
    (room₁ : 2 ^ b₁ ≤ (g₁ + 1) * l₁)
    (hrow : ∀ {A : Set (Table ((a₁ + b₁) + (a₂ + b₂)))} {k : ℕ}, Store A k →
      ∀ rt : Fin (a₂ + b₂) → Table ((a₁ + b₁) + (a₂ + b₂)), (∀ t, rt t ∈ A) →
        Store (Set.range (fun (j : Fin w') (x : Bits ((a₁ + b₁) + (a₂ + b₂))) =>
          row (fun i => rt i x) j) ∪ A) (k + rowCost)) :
    MCSP (fun x : Bits ((a₁ + b₁) + (a₂ + b₂)) =>
        decide (Pm (fun cc => val (row (fun t => (x (Fin.natAdd (a₁ + b₁) t) ^^
            sh (fun i => x (Fin.castAdd (a₂ + b₂) i)) t)) cc))
          (eN (fun i => x (Fin.castAdd (a₂ + b₂) i))) = 1))
      ((2 * 2 ^ a₁ + 2 * 2 ^ b₁ + (g₁ + 1) * 2 ^ l₁ + (a₂ + b₂) * (2 ^ a₁ * (g₁ + 1) + 2 ^ a₁)) +
        (a₂ + b₂) + rowCost + c +
        (2 * 2 ^ (a₁ + b₁) + N + N)) := by
  set n := (a₁ + b₁) + (a₂ + b₂) with hn
  let A0 : Set (Table n) := Set.range (xin n)
  have s0 : Store A0 0 := start n
  let jw : Fin (a₁ + b₁) → Table n := fun i => xin n (Fin.castAdd (a₂ + b₂) i)
  let vw : Fin (a₂ + b₂) → Table n := fun t => xin n (Fin.natAdd (a₁ + b₁) t)
  have hjw : ∀ i, jw i ∈ A0 := fun i => ⟨_, rfl⟩
  have hvw : ∀ t, vw t ∈ A0 := fun t => ⟨_, rfl⟩
  -- shift lookup
  have s1 := lookup_bits (J := Fin (a₂ + b₂)) s0 jw hjw room₁ (fun t jb => sh jb t)
  set A1 : Set (Table n) :=
    Set.range (fun (t : Fin (a₂ + b₂)) (x : Bits n) => sh (fun i => jw i x) t) ∪ A0 with hA1
  let S : Fin (a₂ + b₂) → Table n := fun t x => sh (fun i => jw i x) t
  -- row address
  let Rr : Fin (a₂ + b₂) → Table n := fun t x => vw t x ^^ S t x
  have s2 := s1.bulk Rr 1 (fun t B j sub hb =>
    hb.gate (fun p q => p ^^ q) (sub (Or.inr (hvw t))) (sub (Or.inl ⟨t, rfl⟩)))
  -- row data lookup
  have hR : ∀ t, Rr t ∈ (Set.range Rr ∪ A1) := fun t => Or.inl ⟨t, rfl⟩
  have s3 := hrow s2 Rr hR
  let W : Fin w' → Table n := fun cc x => row (fun t => Rr t x) cc
  have hW : ∀ cc, W cc ∈ (Set.range (fun (j : Fin w') (x : Bits n) => row (fun i => Rr i x) j) ∪
      (Set.range Rr ∪ A1)) := fun cc => Or.inl ⟨cc, rfl⟩
  obtain ⟨Z, hZr, s4⟩ := hPm _ W _ _ s3 hW
  have hjw4 : ∀ i, jw i ∈ (Set.range Z ∪ (Set.range (fun (j : Fin w') (x : Bits n) =>
      row (fun i => Rr i x) j) ∪ (Set.range Rr ∪ A1))) :=
    fun i => Or.inr (Or.inr (Or.inr (Or.inr (hjw i))))
  have hZ4 : ∀ cc, Z cc ∈ (Set.range Z ∪ (Set.range (fun (j : Fin w') (x : Bits n) =>
      row (fun i => Rr i x) j) ∪ (Set.range Rr ∪ A1))) := fun cc => Or.inl ⟨cc, rfl⟩
  have s5 := select_store s4 jw hjw4 eN Z hZ4
  have fin := s5.finish (Set.mem_insert _ _)
  have heq : (fun x : Bits n => decide (Z (eN (fun i => jw i x)) x = true)) =
      (fun x : Bits n => decide (Pm (fun cc => val (row (fun t => (x (Fin.natAdd (a₁ + b₁) t) ^^
            sh (fun i => x (Fin.castAdd (a₂ + b₂) i)) t)) cc))
          (eN (fun i => x (Fin.castAdd (a₂ + b₂) i))) = 1)) := by
    funext x
    have h1 := hZr (eN (fun i => jw i x)) x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro hz
      have : val (Z (eN fun i => jw i x) x) = 1 := by rw [hz]; rfl
      rw [h1] at this
      exact this
    · intro hz
      have : val (Z (eN fun i => jw i x) x) = 1 := by rw [h1]; exact hz
      cases hb : Z (eN fun i => jw i x) x
      · rw [hb] at this; exact absurd this (by decide)
      · rfl
  rw [heq] at fin
  convert fin using 1
  simp only [Fintype.card_fin]
  omega

end DenseMcsp
