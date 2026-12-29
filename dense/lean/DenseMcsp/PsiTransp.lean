/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CondenserMatrix

set_option linter.unusedSectionVars false

/-!
# The transpose of the stacked observation, coordinate by coordinate
-/

namespace DenseMcsp

open Finset Module
open scoped Classical

variable {ι κ G : Type} {P : ℕ} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {b B : ℕ}

theorem Psi_transpose_apply (off : κ → G → Fin P → ι) (D : Matrix ι' (Fin b) (ZMod 2))
    (E : Matrix ι' (κ × Fin P) (ZMod 2)) {j : ℕ} {G' : Type}
    (Ec : (ι → ZMod 2) →ₗ[ZMod 2] (Fin j × G' → ZMod 2)) (T : ℕ)
    (ξ : (Fin T → ((Fin B → (κ → G)) × (ι' → ZMod 2))) × (Fin j → G'))
    (y : ((Fin T × Fin B × Fin b) ⊕ Fin j) → ZMod 2) (c : ι) :
    (LinearMap.toMatrix' (Psi G off D E Ec T ξ)).transpose.mulVec y c =
      (∑ t : Fin T, ∑ i : Fin B, ∑ l : κ × Fin P,
        (if γb off ((ξ.1 t).1 i) l = c then (1 : ZMod 2) else 0) *
          ((Hz D E (ξ.1 t).2).transpose.mulVec (fun k => y (Sum.inl (t, i, k)))) l) +
      ∑ i : Fin j, y (Sum.inr i) * Ec (Pi.single c 1) (i, ξ.2 i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, LinearMap.toMatrix'_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Psi, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      ostage_apply, Matrix.mulVec, dotProduct, resG, LinearMap.funLeft_apply]
    simp only [Pi.single_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Psi, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, ofinal]
    ring

end DenseMcsp
