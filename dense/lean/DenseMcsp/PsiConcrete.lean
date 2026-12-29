/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.PsiTransp

set_option linter.unusedSectionVars false

/-!
# The concrete block layout `ι = κ × G × Fin P`
-/

namespace DenseMcsp

open Finset Module
open scoped Classical

variable {κ G : Type} {P : ℕ} [Fintype κ] [DecidableEq κ] [Fintype G] [DecidableEq G]

/-- The block layout: coordinate `(k, g, r)` is position `r` of block `g` in interval `k`. -/
def offC (κ G : Type) (P : ℕ) : κ → G → Fin P → κ × G × Fin P := fun k g r => (k, g, r)

theorem blockSpec_offC : BlockSpec G (offC κ G P) where
  inj := fun k g r r' h => by
    simp only [offC, Prod.mk.injEq, true_and] at h
    exact h
  part := fun c => by
    refine ⟨(c.1, c.2.1), ?_, ?_⟩
    · simp only [blkOf, offC, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨c.2.2, rfl⟩
    · rintro ⟨k, g⟩ hc
      simp only [blkOf, offC, Finset.mem_image, Finset.mem_univ, true_and] at hc
      obtain ⟨r, hr⟩ := hc
      rw [← hr]

theorem ind_sum (ω : κ → G) (k : κ) (g : G) (r : Fin P) (w : κ × Fin P → ZMod 2) :
    ∑ l : κ × Fin P, (if γb (offC κ G P) ω l = (k, g, r) then (1 : ZMod 2) else 0) * w l =
      (if ω k = g then 1 else 0) * w (k, r) := by
  rw [Finset.sum_eq_single (k, r)]
  · simp only [γb, offC, Prod.mk.injEq, true_and, and_true]
  · rintro ⟨k', r'⟩ _ hne
    have : ¬ γb (offC κ G P) ω (k', r') = (k, g, r) := by
      simp only [γb, offC, Prod.mk.injEq]
      rintro ⟨h1, _, h3⟩
      exact hne (by rw [h1, h3])
    simp [this]
  · simp

variable [MeasurableSpace G] [DiscreteMeasurableSpace G] [Nonempty G] [AddCommGroup G] [Inhabited G]
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {b B : ℕ}

theorem Psi_transpose_concrete (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' (κ × Fin P) (ZMod 2))
    {j : ℕ} {G' : Type}
    (Ec : ((κ × G × Fin P) → ZMod 2) →ₗ[ZMod 2] (Fin j × G' → ZMod 2)) (T : ℕ)
    (ξ : (Fin T → ((Fin B → (κ → G)) × (ι' → ZMod 2))) × (Fin j → G'))
    (y : ((Fin T × Fin B × Fin b) ⊕ Fin j) → ZMod 2) (k : κ) (g : G) (r : Fin P) :
    (LinearMap.toMatrix' (Psi G (offC κ G P) D E Ec T ξ)).transpose.mulVec y (k, g, r) =
      (∑ t : Fin T, ∑ i : Fin B,
        (if (ξ.1 t).1 i k = g then (1 : ZMod 2) else 0) *
          ((Hz D E (ξ.1 t).2).transpose.mulVec (fun k' => y (Sum.inl (t, i, k')))) (k, r)) +
      ∑ i : Fin j, y (Sum.inr i) * Ec (Pi.single (k, g, r) 1) (i, ξ.2 i) := by
  rw [Psi_transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  exact ind_sum _ k g r _

end DenseMcsp
