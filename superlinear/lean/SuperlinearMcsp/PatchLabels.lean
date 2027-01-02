/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.Labels
import SuperlinearMcsp.PatchEval

/-!
# Charging the external bits once across all the local programs
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d D k m v b s l a T : ℕ}

variable {W : Type} [Fintype W] [Fintype V]
variable {A : Family (Inputs m) V E p d}

theorem Labels.patch (h : A.Labels s a T) (ha : a < 2 ^ b)
    (hw : ∀ i j, A.width i j < 2 ^ b)
    (B : Family (Inputs m) W F g D) (parent : B.Term → A.Term)
    (e : B.Term → (Group p V ≃ Group g W × Fin k))
    (c : ListCode M l) (r : M → Patch k d D (ZMod m))
    (z : B.Term → Group g W → M)
    (hf : ∀ i, B.factors i = applyPatch (A.shape (parent i)) (A.width (parent i))
      (e i) r (z i) (A.factors (parent i))) :
    B.Labels (LocalChart.bits k d b s l) (k*a) T := by
  obtain ⟨L,u,hu⟩ := h
  let size (i : A.Term) (y : Group p V) : Word b :=
    ⟨(u.external i [] y).length,lt_of_le_of_lt (hu.each i [] y) ha⟩
  let v : Rules B (Tag L M k d b) (LocalChart.bits k d b s l) := {
    code := LocalChart.code k d b u.code c
    table := LocalChart.run k b u.table r
    label i := tag (A.shape (parent i)) (A.width (parent i)) (e i) (hw (parent i))
      (u.label (parent i)) (size (parent i)) (z i)
    external i x := pack (e i) (u.external (parent i) x)
    agrees i x := by
      rw [hf]
      exact interpret _ _ _ r (z i) u.table _ (size (parent i)) (hw (parent i))
        _ _ x (hu.fixed _ _) (u.agrees _ _)
  }
  refine ⟨_,v,?_,?_,?_⟩
  · intro i x y
    change (pack _ (u.external _ x) y).length = (pack _ (u.external _ []) y).length
    rw [packed_length,packed_length]
    exact Fintype.sum_congr _ _ fun _ ↦ hu.fixed _ _ _
  · exact fun i x y ↦ packed_le (e i) (hu.each (parent i) x) y
  · exact fun i x ↦ (packed_sum (e i) (u.external (parent i) x)).trans_le (hu.total _ _)

end SuperlinearMcsp.RegularNetwork.Family
