/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Router
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two exact word routing tests implement one shift of all positions

Write the word address in two parts with a and j bits. A label includes j
further bits selecting a position in the payload. Swapping the two j-bit
fields lets a second word test move the payload bits horizontally. Extra
payload bits have zero values on both sides.
-/

namespace SuperlinearMcsp.ShiftLeg

open Router Packet WordRead
open scoped Classical

variable {a j k : ℕ}

abbrev Address (a j : ℕ) := Word a × Word j
abbrev Site (a j : ℕ) := Address a j × Word j
abbrev Row (a j : ℕ) := Site a j → Bool

def xor (i m : Word k) : Word k := ⟨i.val ^^^ m.val, Nat.xor_lt_two_pow i.isLt m.isLt⟩

@[simp] theorem cancel (i m : Word k) : xor (xor i m) m = i := by
  apply Fin.ext
  simp [xor, Nat.xor_assoc]

@[simp] theorem xor_zero (i : Word k) : xor i 0 = i := by
  apply Fin.ext
  simp [xor]

theorem xor_comm (i m : Word k) : xor i m = xor m i := Fin.ext (Nat.xor_comm i.val m.val)

def change (p m : Address a j) : Address a j := (xor p.1 m.1, xor p.2 m.2)

def shift (i m : Site a j) : Site a j := (change i.1 m.1, xor i.2 m.2)

@[simp] theorem change_cancel (p m : Address a j) : change (change p m) m = p := by
  simp [change]

@[simp] theorem shift_cancel (i m : Site a j) : shift (shift i m) m = i := by
  simp [shift]

theorem shift_comm (i m : Site a j) : shift i m = shift m i := by
  simp [shift, change, xor_comm]

theorem unique_mask (i l : Site a j) : ∃! m, shift i m = l := by
  have inv (m : Site a j) : shift i (shift i m) = m := by
    rw [shift_comm i (shift i m), shift_comm i m, shift_cancel]
  exact ⟨shift i l, inv l, fun m hm ↦ (inv m).symm.trans (congrArg (shift i) hm)⟩

def addr (a j : ℕ) : Address a j ≃ Word (a + j) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 a j).symm)

def field (h : 2 ^ j ≤ a + j) (x : Word j → Bool) : Word (a + j) :=
  ⟨encode (List.ofFn x), by
    refine (encode_lt _).trans_le ?_
    rw [List.length_ofFn]
    exact Nat.pow_le_pow_right (by decide) h⟩

theorem field_injective (h : 2 ^ j ≤ a + j) : Function.Injective (field h) := by
  intro x y he
  have eq : encode (List.ofFn x) = encode (List.ofFn y) := congrArg Fin.val he
  have dec (z : Word j → Bool) : digits (2 ^ j) (encode (List.ofFn z)) = List.ofFn z := by
    simpa using digits_encode (List.ofFn z)
  exact List.ofFn_injective ((dec x).symm.trans ((congrArg (digits _) eq).trans (dec y)))

def payload (h : 2 ^ j ≤ a + j) (x : Row a j) : Bank (a + j) :=
  fun i ↦ field h (fun k ↦ x ((addr a j).symm i, k))

def translation (m : Address a j) : Bank (a + j) :=
  fun i ↦ addr a j (change ((addr a j).symm i) m)

def instanceOf (h : 2 ^ j ≤ a + j) (m : Address a j) (x y : Row a j) : Instance (a + j) :=
  ⟨translation m, translation m, payload h x, payload h y⟩

def test (h : 2 ^ j ≤ a + j) (m : Address a j) (x y : Row a j) :=
  check (a + j) (pack (instanceOf h m x y))

def permute (m : Address a j) (x : Row a j) : Row a j := fun i ↦ x (change i.1 m, i.2)

theorem test_iff (h : 2 ^ j ≤ a + j) (m : Address a j) (x y : Row a j) :
    test h m x y = true ↔ permute m x = y := by
  rw [test, check_pack]
  constructor
  · intro ht
    funext i
    have he := (ht (addr a j i.1)).2
    simp only [instanceOf, payload, translation, Equiv.symm_apply_apply] at he
    exact congrFun (field_injective h he) i.2
  · rintro rfl i
    simp only [instanceOf, translation, payload, Equiv.symm_apply_apply, change_cancel,
      Equiv.apply_symm_apply, permute, and_self]

def exchange (x : Row a j) : Row a j := fun i ↦ x ((i.1.1, i.2), i.1.2)

def moved (m : Site a j) (x : Row a j) : Row a j := fun i ↦ x (shift i m)

theorem second (h : 2 ^ j ≤ a + j) (m : Site a j) (x y : Row a j) :
    test h (0, m.2) (exchange (permute m.1 x)) (exchange y) = true ↔ moved m x = y := by
  rw [test_iff]
  constructor
  · intro ht
    funext i
    simpa [moved, shift, permute, exchange, change] using congrFun ht ((i.1.1, i.2), i.1.2)
  · rintro rfl
    funext i
    simp [moved, shift, permute, exchange, change]

end SuperlinearMcsp.ShiftLeg
