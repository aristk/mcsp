/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RoundStart

/-!
# Restoring the degree of every summand with one collection of shapes

The narrow layout is fixed before widths and vertex factors are read.
Each restored graph has the same number of positions as its input,
including the positions that store private fields.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger
variable {H v : ℕ}

def charge (H : ℕ) := (2:ℝ)^100 * FirstScale.factor H

def multiplier (H : ℕ) := restorationFactor (baseDegree H) (charge H)

theorem multiplier_nonneg (H : ℕ) : 0 ≤ multiplier H := by
  unfold multiplier restorationFactor charge
  positivity

theorem gain (f : FirstScale.Fixed H) :
    multiplier H * Price.rho ^ rounds H ≤ 1 / 4 := by
  unfold multiplier restorationFactor baseDegree charge
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact f.contraction.2

theorem end_size [Fintype V] :
    Fintype.card (Group g (Group (span H) V)) =
      Fintype.card (Group (g + span H) V) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,pow_add,Nat.mul_assoc]

variable {J : ℕ} [CommSemiring R]

def Restores (R : Type) [CommSemiring R] (H J : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (g : ℕ),
  ∃ (F : Type) (_ : Fintype F)
    (shape : Shape V E (g + span H) (D H) → Shape (Group (span H) V) F g (baseDegree H)),
  ∀ (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E),
    ∃ u : Width g F,
    (∀ m : ℕ, (∀ e, w e ≤ m) → ∀ e, u e ≤ D H ^ 32 * m + J) ∧
    (shape S).energy u ≤ multiplier H * S.energy w +
      J * (Fintype.card (Group (g + span H) V):ℝ)^Price.beta ∧
    ∀ f : Factor (g + span H) (D H) V R,
      ∃ f' : Factor g (baseDegree H) (Group (span H) V) R, (shape S).eval u f' = S.eval w f

variable [Fintype V] [Fintype E]

theorem round_end (hR : Restores R H J) (A : Family R V E (g + span H) (D H))
    (hg : 0 < g) {m : ℕ} {b : ℝ} (hm : A.Bound m) (hb : A.EnergyBound b) :
    ∃ (F : Type) (_ : Fintype F) (B : Family R (Group (span H) V) F g (baseDegree H)),
      B.value = A.value ∧ B.count = A.count ∧ B.Open ∧
      B.Bound (D H ^ 32 * m + J) ∧ B.EnergyBound (multiplier H * b +
        J * (A.positions:ℝ)^Price.beta) := by
  obtain ⟨F,fi,T,hT⟩ := hR V E g
  choose u hw he hf using fun i ↦ hT (A.shape i) (A.width i)
  choose f h using fun i ↦ hf i (A.factors i)
  let B : Family R (Group (span H) V) F g (baseDegree H) :=
    { Layout := A.Layout, Term := A.Term, graph := T ∘ A.graph,
      which := A.which, width := u, factors := f }
  have hv : B.value = A.value := Fintype.sum_congr _ _ h
  obtain ⟨s,hs⟩ := mask_exists hg
  refine ⟨_,_,B.absorb s,(B.absorb_value s).trans hv,rfl,B.absorb_open hs,
    B.absorb_bound s (fun i ↦ hw i m (hm i)), B.absorb_energy s ?_⟩
  intro i
  exact (he i).trans (add_le_add (mul_le_mul_of_nonneg_left (hb i) (multiplier_nonneg H)) le_rfl)

end SuperlinearMcsp.RegularNetwork.Family
