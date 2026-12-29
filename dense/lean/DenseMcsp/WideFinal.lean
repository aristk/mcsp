/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideCore

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The wide lookup: the final store statement
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

attribute [local irreducible] XL YL HL ZL Gv maskP constP maskZ Dv F1 F2 GL GR

theorem wide_core {n a d w ℓ₁ ℓ₂ q m R : ℕ} (hw : w ≤ ℓ₁) (hR : q + m = R + 1)
    {A : Set (Table n)} {k : ℕ}
    (hs : Store A k) (rt : Fin a → Table n) (hrt : ∀ t, rt t ∈ A)
    (idx : Bits a → Slot w ℓ₁ ℓ₂ q m) (hinj : Function.Injective idx)
    (data : Bits a → Fin d → Bool)
    (hbatch : 2 ^ w * (Alab w ℓ₁ + Alab w ℓ₁) ≤ q * (d * (3 * 2 ^ w - 2))) :
    Store (Set.range (fun (j : Fin d) (x : Bits n) => data (rowAt rt x) j) ∪ A)
      (k + (2 * 2 ^ a + ((2 * w + 1) * ℓ₁ + (2 * w + 1) * ℓ₂ + (2 * w + 1) * ℓ₁ +
        (2 * w + 1) * w + 3 * (2 * w + 1) + (q + m)) * 2 ^ a
        + (Alab w ℓ₁ + Alab w ℓ₂ + Alab w ℓ₁ + (2 * w + 1) * 2 ^ w)
        + Alab w ℓ₁ + Alab w ℓ₂ * ((2 * w + 1) * 2 ^ w)
        + q * (d * (3 * 2 ^ w - 2)) + (q + m) * d * (3 * 2 ^ w - 3) + (q + m) * d + d * R)) := by
  classical
  obtain ⟨asg, P, hinjA, hG, hI, hr⟩ := wide_stage1 (d := d) (ℓ₂ := ℓ₂) (q := q) (m := m) hw hs rt
    hrt idx hinj data hbatch
  have H1 := hr.phis (I := Fin (q + m) × Fin d) w
    (fun bj s => phiB idx data asg hw bj.1 bj.2 s)
    (fun bj π => Gv idx data asg (gateB idx data asg hw bj.1 bj.2 π))
    (fun bj π => hG _) (fun bj s => rfl)
  have H2 := H1.gates (I := Fin (q + m) × Fin d)
    (fun bj s => (phiB idx data asg hw bj.1 bj.2 s && indB bj.1 s)) (fun _ => and)
    (fun bj => phiB idx data asg hw bj.1 bj.2) (fun bj => fII bj.1)
    (fun bj => Or.inr ⟨bj, rfl⟩) (fun bj => Or.inl (hI _)) (fun bj s => rfl)
  have H3 := H2.disjs R (I := Fin d) (outS idx data asg hw)
    (fun j b s => (phiB idx data asg hw (Fin.cast hR.symm b) j s && indB (Fin.cast hR.symm b) s))
    (fun j b => Or.inr ⟨(Fin.cast hR.symm b, j), rfl⟩) (by
      intro j s
      unfold outS
      congr 1
      apply propext
      constructor
      · rintro ⟨b, hb⟩
        exact ⟨Fin.cast hR b, by simpa using hb⟩
      · rintro ⟨b, hb⟩
        exact ⟨Fin.cast hR.symm b, hb⟩)
  obtain ⟨W, hW, hst⟩ := H3
  refine hst.keep ?_ (le_of_eq ?_)
  · rintro f (⟨j, rfl⟩ | hf)
    · refine Or.inl ⟨outS idx data asg hw j, hW (Or.inr ⟨j, rfl⟩), ?_⟩
      funext x
      simp only [lt]
      rw [outS_eq idx data asg hw hinjA j, Dv_idx idx data hinj]
    · exact Or.inr (Or.inr hf)
  · simp only [Fintype.card_prod, Fintype.card_fin]
    ring

end DenseMcsp
