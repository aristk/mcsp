/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleSites

/-!
# Installing monochromatic and diagonal equalities

On a moved diagonal the shared field has width zero. Its equality
factor uses the two separate old fields, now available at the same
position. The empty slot contributes multiplicity one.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalPrice GlobalDecompose ColorCoordinates Color LocalProduct
open scoped Classical

variable {V E R : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d) (a : Omega n) (w : Width p E)

variable [Fintype V] [Fintype E] [CommSemiring R]

theorem mono_contract (move : Bool) :
    Routes (C.atStep u hd a w move) (monoLeg (S.upper h) u hd move)
      (monoWidth d (C.wires u hd a) w)
      (fun x ↦ ∏ m, agree R w x (C.monoEdge u hd a m)) := by
  apply Routes.single _ _ (fun m x ↦ agree R w x (C.monoEdge u hd a m))
  intro m
  have hh := C.mono_locations u hd a _ m (C.mono_edge u hd a m) move
  exact check_contract (monoLeg (S.upper h) u hd move m)
    (C.read_end u hd a w move _ _ 0 (hh 0))
    (C.read_end u hd a w move _ _ 1 (hh 1))

omit [Fintype E] in
theorem diagonal_contract (move : Bool) :
    Routes (C.atStep u hd a w move) (diagonalLeg ((S.upper h).reduced u))
      (fun z ↦ if move then 0 else diagonalWidth d (C.wires u hd a) w z)
      (fun x ↦ ∏ z, agree R w x (C.diagEdge u hd a z)) := by
  apply Routes.single _ _ (fun z x ↦ agree R w x (C.diagEdge u hd a z))
  intro z
  let e := C.diagEdge u hd a z
  let L := diagonalLeg ((S.upper h).reduced u) z
  have hr := C.read_rest u hd a w move e z.1.1 z.1.2 z.1.2 z.2 (C.diag_edge u hd a z)
  have hm := C.read_mobile u hd a w move e z.1.1 z.1.2 z.1.2 z.2 (C.diag_edge u hd a z)
  cases move
  · have hh := check_contract (R := R) (n := w e) L hm hr
    have hc : (fun x ↦ LocalProduct.check R (C.atMobile a w x e) (C.atRest a w x e)) =
        (fun x ↦ agree R w x e) := by
      funext x
      rw [C.orient a w x e]
      by_cases h : C.atMobile a w x e = C.atRest a w x e
      · rw [h]
      · simp [LocalProduct.check,h,Ne.symm h]
    rw [hc] at hh
    exact hh
  · have hh := local_contract (R := R) L hr hm
    simp_rw [← C.orient a w] at hh
    exact hh

end SuperlinearMcsp.RegularNetwork.Shape.Paint
