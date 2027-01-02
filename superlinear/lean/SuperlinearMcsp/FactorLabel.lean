/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.FactorParity

/-! # Relabelling the inputs and padding a verified block to a prescribed size. -/

noncomputable section

namespace SuperlinearMcsp.FactorNet.Net

open scoped Classical

variable {X Y R : Type} [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem rename_pull {B E : Type} (e : X ≃ Y) (x : Y → B) (v : E → B) :
    Sum.elim x v ∘ Sum.map e id = Sum.elim (x ∘ e) v := by
  funext u
  cases u <;> rfl

def rename (D : Net X R) (e : X ≃ Y) : Net Y R where
  V := D.V
  E := D.E
  cell v := (D.cell v).map (Sum.map e id)
  incidence := by
    intro g h
    simp only [Cell.map_mass,rename_pull,D.incidence,Function.comp_apply,Equiv.sum_comp]

variable [CommSemiring R] (D : Net X R)

theorem rename_eval (e : X ≃ Y) (y : Y → Bool) : (D.rename e).eval y = D.eval (y ∘ e) := by
  unfold eval rename
  dsimp only
  simp only [Cell.map_eval,rename_pull]

def unitCell (Y : Type) (R : Type) [One R] : Cell Y R where
  size := 0
  degree := by decide
  port := Fin.elim0
  factor _ := 1

def addOnes (k : ℕ) : Net X R where
  V := D.V ⊕ Fin k
  E := D.E
  cell := Sum.elim D.cell (fun _ ↦ unitCell _ _)
  incidence := by
    intro g h
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,D.incidence]
    simp [unitCell,Cell.mass]

theorem addOnes_eval (k : ℕ) (x : X → Bool) : (D.addOnes k).eval x = D.eval x := by
  unfold eval addOnes
  dsimp only
  apply Fintype.sum_congr
  intro u
  rw [Fintype.prod_sum_type]
  simp [unitCell,Cell.eval]

theorem pad {m : ℕ} (hm : D.order ≤ m) :
    ∃ B : Net X R, B.order = m ∧ B.width = D.width ∧ B.eval = D.eval := by
  refine ⟨D.addOnes (m-D.order),?_,rfl,funext (D.addOnes_eval _)⟩
  change Fintype.card (D.V ⊕ Fin (m-D.order)) = m
  rw [Fintype.card_sum,Fintype.card_fin]
  exact Nat.add_sub_of_le hm

end SuperlinearMcsp.FactorNet.Net
