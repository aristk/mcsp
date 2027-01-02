/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Iteration
import SuperlinearMcsp.PatchEval

/-!
# Local interface for the degree restoration at the end of each round
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d k m v b s l a T H J K : ℕ}

open Trigger

/-- The extra constant K is added to the record length once per
round. It may depend on the first scale but not on the lifted index,
the numbers of vertices or edges, or the dynamic widths. -/
def CodedRestore (m H J K : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (g : ℕ),
  ∃ (F : Type) (_ : Fintype F)
    (shape : Shape V E (g + span H) (D H) → Shape (Group (span H) V) F g (baseDegree H)),
  ∀ b : ℕ, ∃ (L : Type) (_ : ListCode L (K * (b+1)))
    (r : L → Patch 1 (D H) (baseDegree H) (ZMod m)),
  ∀ (S : Shape V E (g + span H) (D H)) (w : Width (g + span H) E), (∀ i, w i < 2 ^ b) →
    ∃ (u : Width g F)
      (e : Group (g + span H) V ≃ Group g (Group (span H) V) × Fin 1)
      (z : Group g (Group (span H) V) → L),
    (∀ l : ℕ, (∀ i, w i ≤ l) → ∀ i, u i ≤ D H ^ 32 * l + J) ∧
    (shape S).energy u ≤ multiplier H * S.energy w +
      J * (Fintype.card (Group (g + span H) V):ℝ)^Price.beta ∧
    ∀ x, LocalChart.contract S w e (shape S) u (r ∘ z) x =
      ∏ i, agree (ZMod m) w x i

theorem CodedRestore.restores (h : CodedRestore m H J K) : Restores (ZMod m) H J := by
  intro V E vi ei g
  obtain ⟨F,fi,T,hT⟩ := h V E g
  refine ⟨F,fi,T,?_⟩
  intro S w
  let b := ∑ i, w i
  have hw (i) : w i < 2 ^ b :=
    lt_of_le_of_lt (Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)) Nat.lt_two_pow_self
  obtain ⟨L,_,r,hr⟩ := hT b
  obtain ⟨u,e,z,hu,hE,hc⟩ := hr S w hw
  refine ⟨u,hu,hE,?_⟩
  intro f
  refine ⟨transform S w e (r ∘ z) f,?_⟩
  rw [transform_eval,S.cut_eval]
  simp only [hc]

end SuperlinearMcsp.RegularNetwork.Family
