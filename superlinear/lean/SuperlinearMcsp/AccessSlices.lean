/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AccessKeys
import SuperlinearMcsp.UniformLeg
import SuperlinearMcsp.Subcalls

/-!
# Exact routing of a memory record in constant many word tests

Transfer one presence bit and four groups of words, using the very same
addresses for every test. In particular the padding words cannot be
exchanged with an all-zero record.
-/

noncomputable section

namespace SuperlinearMcsp.AccessSlices

open AccessKeys Router Padding
open scoped Classical

variable {b c H n : ℕ}

abbrev Lane (c : ℕ) := Option (Fin 4 × Fin c)

theorem lanes (c : ℕ) : Fintype.card (Lane c) = 4*c+1 := by simp [Lane]

def chunk (H : ℕ) (u : Word b) (i : Fin c) : Word H :=
  field H (u.val >>> (H*i.val))

theorem chunk_bit (u : Word b) (i : Fin c) (j : Fin H) :
    (chunk H u i).val.testBit j.val = u.val.testBit (H*i.val+j.val) := by
  simp [chunk,field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,j.isLt]

theorem chunk_inj (hp : 0 < H) (hw : b ≤ c*H) {x y : Word b}
    (h : ∀ i : Fin c, chunk H x i = chunk H y i) : x = y := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < b
  · let i : Fin c := ⟨k/H,(Nat.div_lt_iff_lt_mul hp).mpr (hk.trans_le hw)⟩
    let j : Fin H := ⟨k%H,Nat.mod_lt k hp⟩
    have e : H*i.val+j.val = k := Nat.div_add_mod k H
    exact e ▸ ((chunk_bit x i j).symm.trans ((congrArg (fun z : Word H ↦
      z.val.testBit j.val) (h i)).trans (chunk_bit y i j)))
  · have he (v : Word b) : v.val.testBit k = false := by
      have hh := Nat.testBit_mod_two_pow v.val b k
      simpa only [Nat.mod_eq_of_lt v.isLt,decide_eq_false hk,Bool.false_and] using hh
    rw [he x,he y]

def part (u : Key b) (i : Fin 4) : Word b :=
  if i = 0 then u.1 else if i = 1 then u.2.1 else if i = 2 then u.2.2.1 else u.2.2.2

def payload (H c : ℕ) : WithTop (Key b) → Lane c → Word H :=
  WithTop.recTopCoe (fun j ↦ match j with | none => field H 1 | some _ => 0) fun u j ↦
    match j with
    | none => 0
    | some (i,k) => chunk H (part u i) k

theorem payload_inj (hp : 0 < H) (hw : b ≤ c*H) :
    Function.Injective (payload (b := b) H c) := by
  intro u v he
  have hh := congrFun he none
  have hn : field H 1 ≠ 0 := by
    have h : 1 < 2^H := Nat.one_lt_two_pow hp.ne'
    exact fun e ↦ (show (1:ℕ) ≠ 0 by decide) ((Nat.mod_eq_of_lt h).symm.trans
      (congrArg Fin.val e))
  induction u using WithTop.recTopCoe <;> induction v using WithTop.recTopCoe
  · rfl
  · exact (hn hh).elim
  · exact (hn hh.symm).elim
  · rename_i u v
    have hu (i : Fin 4) : part u i = part v i :=
      chunk_inj hp hw fun j ↦ congrFun he (some (i,j))
    exact congrArg (fun z : Key b ↦ (z : WithTop (Key b)))
      (Prod.ext (hu 0) (Prod.ext (hu 1) (Prod.ext (hu 2) (hu 3))))

def request (hn : n = 2^H) (x y : Row n (Key b)) (m : Maps n) (i : Lane c) : Instance H :=
  let v := Subcalls.relabel (finCongr hn) (Subcalls.Call.mk m.a m.p
      (fun j ↦ payload H c (x j) i) (fun j ↦ payload H c (y j) i))
  ⟨v.a,v.p,v.x,v.y⟩

theorem routes (hp : 0 < H) (hw : b ≤ c*H) (hn : n = 2^H)
    (x y : Row n (Key b)) (m : Maps n) :
    (∀ i : Lane c, Routes (request hn x y m i)) ↔ Stable.Transfer m.a m.p x y := by
  have h (i : Lane c) : Routes (request hn x y m i) ↔
      Stable.Transfer m.a m.p (fun j ↦ payload H c (x j) i) (fun j ↦ payload H c (y j) i) :=
    Subcalls.good_relabel (finCongr hn) (Subcalls.Call.mk m.a m.p
      (fun j ↦ payload H c (x j) i) (fun j ↦ payload H c (y j) i))
  rw [forall_congr' h]
  exact ⟨fun h j ↦ ⟨(h none j).1,payload_inj hp hw (funext fun i ↦ (h i j).2)⟩,
    fun h i ↦ h.map fun z ↦ payload H c z i⟩

end SuperlinearMcsp.AccessSlices
