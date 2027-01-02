/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockImage

/-!
# The base block image computes the original function at every external input
-/

noncomputable section

namespace SuperlinearMcsp.BlockImage

open FactorNet XorNetwork ShiftLeg Router VerifierGraph VerifierPanel
open scoped Classical

variable {X M E : Type} {ℓ H r m : ℕ}

variable (G : Graph ℓ H m)

def edges := Fintype.card (G.M ⊕ G.block.E)

def hidden : G.M ⊕ G.block.E ≃ Fin (edges G) := Fintype.equivFin _

def vertex : G.block.V ≃ Fin m := Fintype.equivFinOfCardEq G.order

def numbered : Rows (Input ℓ H) ℓ m (edges G) :=
  fun i ↦ row G.shift (hidden G) (G.block.cell ((vertex G).symm i))

def external (D : WordRead.Bits) : Word ℓ × Input ℓ H → Bool :=
  Function.uncurry (input (ParityCost.prefixBits (2^ℓ * ScheduledRam.given H) D))

theorem denotes (D : WordRead.Bits) :
    denote (numbered G) (external D) = G.eval D := by
  let e : G.network.E ≃ Word ℓ × Fin (edges G) := lifted (ℓ := ℓ) (hidden G)
  let r : Word ℓ × Fin m ≃ G.network.V := Equiv.prodCongr (Equiv.refl (Word ℓ)) (vertex G).symm
  unfold denote Graph.eval Net.eval
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ ?_
  intro z
  refine Fintype.prod_equiv r _ _ ?_
  rintro ⟨i,j⟩
  exact row_eval G.shift (hidden G) (external D) z i (G.block.cell ((vertex G).symm j))

theorem port_bound :
    Fintype.card (Input ℓ H) + 2 * edges G ≤ m*3 := by
  let X := Interface (Input ℓ H) G.M
  let g : X → ℕ := fun _ ↦ 1
  let h : G.block.E → ℕ := fun _ ↦ 1
  have ha := G.block.incidence g h
  have hb : (∑ i, (G.block.cell i).mass (Sum.elim g h)) ≤ G.block.order * 3 := by
    refine le_trans (b := ∑ _ : G.block.V, 3) (Finset.sum_le_sum ?_) (by simp [Net.order])
    intro i _
    have hh : Sum.elim g h = fun _ ↦ 1 := by funext a; cases a <;> rfl
    rw [hh]
    simpa [Cell.mass] using (G.block.cell i).degree
  rw [ha,G.order] at hb
  simp only [g,h,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    Interface,Fintype.card_sum] at hb
  simp only [edges,Fintype.card_sum]
  omega

end SuperlinearMcsp.BlockImage
