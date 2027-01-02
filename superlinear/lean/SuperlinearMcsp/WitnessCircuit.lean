/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WitnessGates
import SuperlinearMcsp.ShallowParity

/-!
# A circuit whose private assignments enumerate exactly the certificates
-/

noncomputable section

namespace SuperlinearMcsp.Witness

open Research.B2 Wires Filler
open scoped Classical

variable {N q k : ℕ}

/-- Slots are packed with one flag followed by the witness bits. -/
def unpack (q k : ℕ) : Bits ((k+1)*(q+1)) ≃ (Fin (k+1) → Slot q) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans ((Equiv.refl _).arrowCongr
      (Fin.consEquiv (fun _ : Fin (q+1) ↦ Bool)).symm))

private theorem unpack_live (N q k : ℕ) (i : Fin (k+1)) :
    Live (Set.range (fun j ↦ fun x : Bits (N+(k+1)*(q+1)) ↦ x j))
      (fun x ↦ unpack q k ((ParityCost.join N _ x).2) i) := by
  constructor
  · exact ⟨Fin.natAdd N (finProdFinEquiv (i,0)),rfl⟩
  · intro j
    exact ⟨Fin.natAdd N (finProdFinEquiv (i,j.succ)),rfl⟩

/-- All auxiliary bits and all gates are charged. -/
theorem compile (V : Circuit (N+q)) (k : ℕ) :
    ∃ (t : ℕ) (W : Circuit (N+t)), t+W.cost ≤ (k+1)*(V.cost+7*q+10) ∧
      ∀ x : Bits N, Shallow.parity W x =
        ((Finset.univ.filter (fun u : Fin (k+1) → Slot q ↦
          certificate (accepted V x) u)).card : ZMod 2) := by
  let t := (k+1)*(q+1)
  let split := ParityCost.join N t
  let x := fun b ↦ (split b).1
  let u := fun b ↦ unpack q k (split b).2
  obtain ⟨W,he,hc⟩ := Wires.finish (certificate_build V x u
    (fun i ↦ ⟨Fin.castAdd t i,rfl⟩) (unpack_live N q k))
  refine ⟨t,W,?_,?_⟩
  · calc
      _ ≤ t+(k+1)*(V.cost+6*q+9) := Nat.add_le_add_left hc _
      _ = _ := by dsimp [t]; ring
  intro b
  rw [Shallow.parity,he,← Finset.sum_boole]
  apply Fintype.sum_equiv (unpack q k)
  intro z
  have hs : split (Fin.append b z) = (b,z) := split.apply_symm_apply (b,z)
  simp only [x,u,hs,TestField.value,decide_eq_true_eq]

end SuperlinearMcsp.Witness
