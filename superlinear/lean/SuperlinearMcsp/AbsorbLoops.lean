/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LocalLoops

/-!
# The final round's private sum

At each position there is a separate summation over its closed fields.
Both ends of such an edge read the same private value.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router ShiftLeg WordRead
open scoped Classical

variable {V E R : Type} {p d : ℕ}
variable (S : Shape V E p d) (w : Width p E)

def socket (v : V) (j : Fin d) : E := (S.port.symm (v,j)).1

theorem socket_owner {v : V} {j : Fin d} (h : S.closed (S.socket v j)) :
    S.owner (S.socket v j) = v := by
  have hh := S.owner_eq _ (S.port.symm (v,j)).2 h
  simpa only [socket, Prod.mk.eta, Equiv.apply_symm_apply] using hh

theorem edge_closed (i : Word p) (v : V) (j : Fin d) (h : S.closed (S.socket v j)) :
    S.edge i v j = (i,S.socket v j) :=
  Prod.ext (S.side_closed _ _ i h) rfl

theorem edge_open (r i : Word p) (v : V) (j : Fin d) (h : ¬S.closed (S.socket v j)) :
    (S.residual r).edge i v j = S.edge i v j := by
  change ((S.residual r).side i (S.socket v j) (S.port.symm (v,j)).2,S.socket v j) =
    (S.side i (S.socket v j) (S.port.symm (v,j)).2,S.socket v j)
  simp only [side,residual,ite_eq_right h]

def unpack (i : Word p) (v : V) (u : Fin d → Bits) (y : S.localFields w i v) (j : Fin d) : Bits :=
  if h : S.closed (S.socket v j) then
    List.ofFn (y ⟨S.socket v j,h,S.socket_owner h⟩)
  else u j

def view (z : Fields w) : Word p × E → Bits := fun e ↦ List.ofFn (z e)

theorem unpack_inputs (r : Word p) (z : Fields w) (i : Word p) (v : V) :
    S.unpack w i v ((S.residual r).inputs (view _ (S.publicFields w z)) i v)
      (S.privateFields w z i v) = S.inputs (view w z) i v := by
  funext j
  unfold unpack
  split
  next h =>
    simp only [inputs,S.edge_closed _ _ _ h]
    rfl
  next h =>
    rw [inputs,S.edge_open _ _ _ _ h,inputs]
    have hn : ¬S.closed (S.edge i v j).2 := h
    let a := S.edge i v j
    have hc : S.remain w a = w a := (S.same w hn).symm
    apply List.ext_getElem
    · simp only [view,List.length_ofFn]
      exact hc
    · intro k hk hk'
      simp only [view,List.getElem_ofFn,publicFields]
      rfl

variable [Fintype V] [Fintype E] [CommSemiring R]

def absorb (F : Factor p d V R) : Factor p d V R :=
  fun i v u ↦ ∑ y : S.localFields w i v, F i v (S.unpack w i v u y)

theorem absorb_eval (r : Word p) (F : Factor p d V R) :
    S.eval w F = (S.residual r).eval (S.remain w) (S.absorb w F) := by
  unfold eval absorb
  have he (z : Fields (S.remain w)) :
      (∏ i, ∏ v, ∑ y : S.localFields w i v,
        F i v (S.unpack w i v ((S.residual r).inputs (view _ z) i v) y)) =
      ∑ y : ∀ i v, S.localFields w i v, ∏ i, ∏ v,
        F i v (S.unpack w i v ((S.residual r).inputs (view _ z) i v) (y i v)) := by
    simp_rw [Fintype.prod_sum]
  unfold view at he
  simp_rw [he]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (S.splitFields w)
  intro z
  exact Fintype.prod_congr _ _ fun i ↦ Fintype.prod_congr _ _ fun v ↦
    congrArg (F i v) (S.unpack_inputs w r z i v).symm

end SuperlinearMcsp.RegularNetwork.Shape
