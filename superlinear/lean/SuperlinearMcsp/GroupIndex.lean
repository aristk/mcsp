/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphOffsets
import SuperlinearMcsp.BundleIndex

/-!
# Groups and their indexed neighbors

Each direction at a group has a return direction at the opposite
group. These form a permutation of all group ports. Removing the
local position digits commutes with crossing any edge.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router
open scoped Classical

variable {V E : Type} {q g t d : ℕ}

abbrev Group (g : ℕ) (V : Type) := Word g × V

theorem other_twice (k : Fin 2) : other (other k) = k := by
  revert k
  decide

def reverseEnd (A : Type) : Equiv.Perm (A × Fin 2) where
  toFun x := (x.1,other x.2)
  invFun x := (x.1,other x.2)
  left_inv x := Prod.ext rfl (other_twice x.2)
  right_inv x := Prod.ext rfl (other_twice x.2)

variable (S : Shape V E q d)

def endPort : (Word q × E) × Fin 2 ≃ Group q V × Fin d :=
  S.incidence.trans (Equiv.prodAssoc _ _ _).symm

theorem endPort_at (x : Word q × E) (k : Fin 2) :
    S.endPort (x,k) = ((S.side x.1 x.2 k,S.endpoint x.2 k),(S.port (x.2,k)).2) := rfl

def neighbor : Equiv.Perm (Group q V × Fin d) :=
  S.endPort.symm.trans ((reverseEnd _).trans S.endPort)

theorem neighbor_end (x : Word q × E) (k : Fin 2) :
    S.neighbor (S.endPort (x,k)) = S.endPort (x,other k) := by
  simp [neighbor,reverseEnd]

@[simp] theorem neighbor_twice (x : Group q V × Fin d) :
    S.neighbor (S.neighbor x) = x := by
  obtain ⟨⟨y,k⟩,rfl⟩ := S.endPort.surjective x
  rw [neighbor_end,neighbor_end,other_twice]

def homeOf (x : Word q × E) (k : Fin 2) := (S.endPort (x,k)).1

def go (O : Group q V) (j : Fin d) := (S.neighbor (O,j)).1
def back (O : Group q V) (j : Fin d) := (S.neighbor (O,j)).2

theorem go_back (O : Group q V) (j : Fin d) :
    S.go (S.go O j) (S.back O j) = O := by simp [go,back]

theorem back_go (O : Group q V) (j : Fin d) :
    S.back (S.go O j) (S.back O j) = j := by simp [go,back]

theorem go_end (x : Word q × E) (k : Fin 2) :
    S.go (S.homeOf x k) (S.port (x.2,k)).2 = S.homeOf x (other k) :=
  congrArg Prod.fst (S.neighbor_end x k)

variable (u : q = g + t) (hd : 2^t = d)

def reduced : Shape V E g d where
  port := S.port
  shift e := ((BundleIndex.join u).symm (S.shift e)).1

def coords : Word q ≃ Word g × Fin d :=
  (BundleIndex.join u).symm.trans (Equiv.prodCongr (Equiv.refl _) (finCongr hd))

def position (V : Type) : Group q V ≃ Group g V × Fin d where
  toFun x := (((coords u hd x.1).1,x.2),(coords u hd x.1).2)
  invFun y := ((coords u hd).symm (y.1.1,y.2),y.1.2)
  left_inv := by intro x; simp
  right_inv := by intro y; simp

def portNumber :
    (Word q × E) × Fin 2 ≃ (Group g V × Fin d) × Fin d :=
  S.endPort.trans (Equiv.prodCongr (position u hd V) (Equiv.refl _))

def top (x : Word q × E) : Word g × E := (((BundleIndex.join u).symm x.1).1,x.2)

theorem top_side (x : Word q × E) (k : Fin 2) :
    ((BundleIndex.join u).symm (S.side x.1 x.2 k)).1 =
      (S.reduced u).side (top u x).1 x.2 k := by
  by_cases hk : k = 0
  · simp [side,hk,top]
  · simp [side,hk,top,reduced,BundleIndex.split_xor,ShiftLeg.change]

theorem port_number_group (x : Word q × E) (k : Fin 2) :
    (S.portNumber u hd (x,k)).1.1 = (S.reduced u).homeOf (top u x) k :=
  Prod.ext (S.top_side u x k) rfl

theorem port_number_position (x : Word q × E) (k : Fin 2) :
    (S.portNumber u hd (x,k)).1.2 = (coords u hd (S.side x.1 x.2 k)).2 := rfl

theorem port_number_direction (x : Word q × E) (k : Fin 2) :
    (S.portNumber u hd (x,k)).2 = (S.port (x.2,k)).2 := rfl

theorem port_number_other (x : Word q × E) (k : Fin 2) :
    (S.portNumber u hd (x,other k)).1.1 = (S.reduced u).go
      (S.portNumber u hd (x,k)).1.1 (S.portNumber u hd (x,k)).2 := by
  rw [port_number_group,port_number_group,port_number_direction]
  exact ((S.reduced u).go_end (top u x) k).symm

end SuperlinearMcsp.RegularNetwork.Shape
