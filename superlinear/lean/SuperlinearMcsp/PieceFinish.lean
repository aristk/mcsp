/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PieceFamily

/-!
# Installing instructions in the numbered ports of a grouped graph
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}

namespace Piece

variable {r : L → Patch k d D R} [CommSemiring R]
variable [Fintype W] [Fintype E] [Fintype I] [Fintype B] [DecidableEq I]

def atSlots (r : L → Patch k d D R) (t : Slot k d → L) : Patch k d D R :=
  fun old new ↦ ∏ s, r (t s) old new

theorem finish (S : Shape V E p d) (w : Width p E)
    (e : Group p V ≃ Group g W × Fin k) (T : Shape W B g D)
    (O : I ≃ Word g × B) {site : I → Fin 2 → Group g W}
    (hs : ∀ i b, T.homeOf (O i) b = site i b)
    {u : I → ℕ} {f : Cut w → R}
    (hp : Piece r (fun v x ↦ localView S w e x v) (fun y ↦ (chart S e y).1) site u f) :
    ∃ t : Group g W → Slot k d → L, ∀ x,
      LocalChart.contract S w e T (fun j ↦ u (O.symm j)) (fun v ↦ atSlots r (t v)) x = f x := by
  obtain ⟨h,hh,ht⟩ := hp
  let j (i : I) (b : Fin 2) := (T.port ((O i).2,b)).2
  obtain ⟨t,ht⟩ := ht j
  refine ⟨fun v s ↦ t ((chart S e).symm ⟨v,s⟩),?_⟩
  intro x
  let U := fun i ↦ u (O.symm i)
  let a := (Equiv.piCongrLeft' (fun i ↦ PairProtocol.Bits (u i)) O).symm
  rw [← hh]
  refine Fintype.sum_equiv a _ _ ?_
  intro z
  have hr : Reads site u j (a z) (fun v ↦ T.panel U v z) := by
    intro i b
    dsimp only [j,a]
    rw [← hs,at_own_port]
    obtain ⟨i,rfl⟩ := O.symm.surjective i
    simp only [Equiv.piCongrLeft'_symm_apply_apply]
    exact congrArg (fun y ↦ List.ofFn (z y)) (O.apply_symm_apply i)
  rw [← ht x (a z) _ hr]
  let q (y : End p E) := r (t y) (localView S w e x (chart S e y).1)
    (T.panel U (chart S e y).1 z)
  change _ = ∏ y, q y
  rw [← Equiv.prod_comp (chart S e).symm q,Fintype.prod_sigma]
  simp only [q,Equiv.apply_symm_apply]
  rfl

end Piece

end SuperlinearMcsp.LocalChart
