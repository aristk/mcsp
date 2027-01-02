/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketOrder

/-!
# Group numbers and in-packet XOR masks

A high-index port refers to a whole shared packet. Its low mask is
constant over all the positions in the group. This holds for the two
ends of a loop as well.
-/

noncomputable section

namespace SuperlinearMcsp.GraphPackets

open Router RegularNetwork Accounting WordRead
open Control (Format)
open scoped Classical

variable {V E X Y : Type} {p g j d : ℕ}

open BundleIndex

abbrev Row (g : ℕ) (X : Type) := Word g × X

def fuse (h : p = g+j) (X : Type) : Row g X × Word j ≃ Row p X where
  toFun x := (join h (x.1.1,x.2),x.1.2)
  invFun x := ((((join h).symm x.1).1,x.2),((join h).symm x.1).2)
  left_inv := by rintro ⟨⟨i,x⟩,k⟩; simp
  right_inv := by rintro ⟨i,x⟩; simp

def fields (h : p = g+j) (z : Row p X → Bits) (x : Row g X) : Accounting.Packet :=
  List.ofFn fun i : Word j ↦ z (fuse h X (x,i))

theorem view_fields (h : p = g+j) (z : Row p X → Bits) (x : Row g X) (i m : Word j) :
    Streams.view i.val ⟨m.val,fields h z x⟩ = z (fuse h X (x,ShiftLeg.xor i m)) :=
  get_ofFn _ (ShiftLeg.xor i m) []

variable (S : Shape V E p d) (h : p = g+j)

def mask (v : V) (k : Fin d) : Word j :=
  let a := S.port.symm (v,k)
  if a.2 = 0 then 0 else ((join h).symm (S.shift a.1)).2

def source (x : Row g V) (k : Fin d) : Row g E :=
  (S.reduced h).edge x.1 x.2 k

theorem end_number (x : Row g V) (k : Fin d) :
    source S h x k = ((S.reduced h).endPort.symm (x,k)).1 := rfl

theorem edge_split (x : Row g V) (k : Fin d) (i : Word j) :
    fuse h E (source S h x k,ShiftLeg.xor i (mask S h x.2 k)) =
      S.edge (join h (x.1,i)) x.2 k := by
  rcases x with ⟨a,v⟩
  obtain ⟨⟨e,b⟩,he⟩ := S.port.surjective (v,k)
  have he' : (S.reduced h).port (e,b) = (v,k) := he
  have hc : source S h (a,v) k = ((S.reduced h).side a e b,e) := by
    simpa only [he',source] using (S.reduced h).edge_at a e b
  rw [hc]
  change fuse h E (((S.reduced h).side a e b,e),ShiftLeg.xor i (mask S h v k)) =
    S.edge (join h (a,i)) v k
  rw [show S.edge (join h (a,i)) v k = (S.side (join h (a,i)) e b,e)
    by simpa only [he] using S.edge_at (join h (a,i)) e b]
  refine Prod.ext ?_ rfl
  change join h ((S.reduced h).side a e b, ShiftLeg.xor i (mask S h v k)) = _
  simp only [mask, ← he, Equiv.symm_apply_apply]
  by_cases hb : b = 0
  · simp [Shape.side,hb]
  · apply (join h).symm.injective
    simp [Shape.side,hb,Shape.reduced,split_shift]

end SuperlinearMcsp.GraphPackets
