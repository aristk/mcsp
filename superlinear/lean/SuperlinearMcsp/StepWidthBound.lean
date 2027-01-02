/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.StepGraph

/-!
# Maximum width and layout count at a grouping step
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color
open scoped Classical

variable {V E R : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

namespace StepData

variable {M A : Type} (B : StepData M A d)

structure Limited (m : ℕ) : Prop where
  mono : ∀ i, B.mono i ≤ m
  diag : ∀ i, B.diag i ≤ m
  left : ∀ i r, B.left i r ≤ m
  right : ∀ i r, B.right i r ≤ m

theorem sum_le {n m : ℕ} (x : Fin n → ℕ) (h : ∀ i, x i ≤ m) :
    widthSum x ≤ n*m :=
  calc
    _ ≤ ∑ _ : Fin n, m := Finset.sum_le_sum (fun i _ ↦ h i)
    _ = _ := by simp

theorem raw_bound {m : ℕ} (h : B.Limited m) (hd₀ : 4 ≤ d) (he : 2 ∣ d)
    (hv : 24 ≤ B.v) (move : Bool) (x : M ⊕ Diagonal A d ⊕ PairFields A d) :
    B.raw he move x ≤ 2*mStar d*m := by
  have hh : m ≤ 2*mStar d*m :=
    Nat.le_mul_of_pos_left _ (by unfold mStar; positivity)
  rcases x with i | (i | ⟨i,c⟩)
  · exact (h.mono i).trans hh
  · cases move
    · exact (h.diag i).trans hh
    · exact Nat.zero_le _
  · have hl := sum_le _ (h.left i)
    have hr := sum_le _ (h.right i)
    exact (channel_bound hd₀ he move (B.high i) _ _ _ hv c).trans (by
      rw [Nat.mul_assoc,two_mul]; exact Nat.add_le_add hl hr)

end StepData

variable [Fintype V] [Fintype E]

theorem width_growth (v : ℕ) (terms : PairKey (Group g V) d → Bool)
    (hd₀ : 4 ≤ d) (he : 2 ∣ d) (hv : 24 ≤ v) {m : ℕ} (hw : ∀ x, w x ≤ m)
    (z : Word g × StepBase V E d) :
    C.stepWidths u hd w v terms he z ≤ 2 * mStar d * m := by
  have hh : (C.stepData u hd w v terms).Limited m :=
    ⟨fun _ ↦ hw _,fun _ ↦ hw _,fun _ _ ↦ hw _,fun _ _ ↦ hw _⟩
  exact StepData.raw_bound _ hh hd₀ he hv _ _

omit [Fintype V] [Fintype E] in
include C in
theorem layout_count : Fintype.card (Omega n × Bool) = 16*d^2 := by
  rw [Fintype.card_prod,C.total,Fintype.card_bool]
  unfold mStar
  ring

end SuperlinearMcsp.RegularNetwork.Shape.Paint
