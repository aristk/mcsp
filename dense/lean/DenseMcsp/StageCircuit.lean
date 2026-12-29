/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Scatter
import DenseMcsp.ReusedMatrix

set_option linter.unusedSectionVars false

/-!
# The transposed stage map as a circuit

`(z, y) ↦ H_zᵀ y = Eᵀ (z ⊙ D y)` costs `c_D + |ι'| + c_E` gates when `y ↦ D y` and `w ↦ Eᵀ w`
cost `c_D`, `c_E`.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank

variable {ι' L : Type} [Fintype ι'] [DecidableEq ι'] [DecidableEq L] {b : ℕ}

theorem SC.hz_transp [Fintype L] (D : Matrix ι' (Fin b) (ZMod 2)) (E : Matrix ι' L (ZMod 2))
    {cD cE : ℕ} (hD : SC (fun v : Fin b → ZMod 2 => D.mulVec v) cD)
    (hE : SC (fun w : ι' → ZMod 2 => E.transpose.mulVec w) cE) :
    SC (fun (x : ι' ⊕ Fin b → ZMod 2) =>
        (Hz D E (fun i => x (Sum.inl i))).transpose.mulVec (fun k => x (Sum.inr k)))
      (cD + Fintype.card ι' + cE) := by
  have h1 : SC (fun (x : ι' ⊕ Fin b → ZMod 2) (o : ι' ⊕ ι') =>
      Sum.elim (fun i => x (Sum.inl i)) (fun i => D.mulVec (fun k => x (Sum.inr k)) i) o)
      (0 + cD) := by
    have hw1 := SC.wire (I := ι' ⊕ Fin b) (O := ι') Sum.inl
    have hw2 := (SC.wire (I := ι' ⊕ Fin b) (O := Fin b) Sum.inr).comp hD
    have hp := SC.pair hw1 (SC.congr hw2 rfl)
    simpa using hp
  have h2 := h1.comp (SC.and_layer (I := ι'))
  have h3 := h2.comp hE
  refine SC.congr (h3.mono (le_of_eq (by ring))) ?_
  funext x
  rw [Hz_transpose_mulVec]
  rfl

end DenseMcsp
