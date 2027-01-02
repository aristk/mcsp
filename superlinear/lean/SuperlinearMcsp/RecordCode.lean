/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ListCode

/-!
# Composable fixed-width fields for short records
-/

noncomputable section

namespace SuperlinearMcsp.ListCode

open WordRead
open scoped Classical

variable {X Y : Type} {n k : ℕ}

def word (n : ℕ) : ListCode (Fin (2^n)) n where
  put i := Packet.digits n i.val
  width _ := Packet.digits_length _ _
  unique := by
    intro i j h
    have hh := congrArg encode h
    dsimp only at hh
    rw [Packet.encode_digits i.isLt,Packet.encode_digits j.isLt] at hh
    exact Fin.ext hh

def finite (X : Type) [Fintype X] : ListCode X (Fintype.card X) :=
  Classical.choice (exists_code (Nat.lt_two_pow_self.le))

def array (a : ListCode X n) (Y : Type) [Fintype Y] (hy : Fintype.card Y = k) :
    ListCode (Y → X) (k*n) :=
  let e := Fintype.equivFinOfCardEq hy
  (a.vector k).pre (fun x i ↦ x (e.symm i)) (by
    intro x y he
    funext j
    simpa using congrFun he (e j))

def resize (a : ListCode X n) (h : n ≤ k) : ListCode X k where
  put x := Packet.pad k (a.put x)
  width x := Packet.pad_length ((a.width x).le.trans h)
  unique := by
    intro x y he
    have hh := congrArg (List.take n) he
    simp only [Packet.pad,List.take_left' (a.width _)] at hh
    exact a.unique hh

def maybe (a : ListCode X n) : ListCode (Option X) (n+1) where
  put x := match x with
    | none => false :: List.replicate n false
    | some y => true :: a.put y
  width x := by cases x <;> simp [a.width]
  unique := by
    intro x y h
    cases x <;> cases y <;> simp_all [a.unique.eq_iff]

end SuperlinearMcsp.ListCode
