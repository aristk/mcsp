/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.EquivFin
import SuperlinearMcsp.Enumeration
import SuperlinearMcsp.Control

/-!
# Exact routing as a predicate on the primary input bits

A length consists of four banks of L words, where L = 2^H. Both addresses
and payloads use all H-bit words. Bits within a word are least significant first.
-/

namespace SuperlinearMcsp.Router

open WordRead Packet Control Enumeration

abbrev Word (H : Nat) := Fin (2 ^ H)
abbrev Bank (H : Nat) := Word H → Word H

def width (H : Nat) := 2 ^ H * H

def inputs (H : Nat) := 4 * width H

variable {H : Nat}

def writeWord (i : Word H) := digits H i.val

def readField (H : Nat) (xs : Bits) : Word H :=
  ⟨encode xs % 2 ^ H, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem read_field (i : Word H) : readField H (writeWord i) = i := by
  apply Fin.ext
  exact (congrArg (· % 2 ^ H) (encode_digits i.isLt)).trans (Nat.mod_eq_of_lt i.isLt)

def bank (f : Bank H) := ((List.ofFn f).map writeWord).flatten

def readBank (H : Nat) (xs : Bits) : Bank H := fun i ↦
  ((unpack (List.replicate (2 ^ H) H) xs).map (readField H)).getD i.val
    ⟨0, Nat.two_pow_pos _⟩

theorem bank_length (f : Bank H) : (bank f).length = width H :=
  rows_length List.length_ofFn fun _ _ ↦ digits_length ..

theorem read_bank (f : Bank H) (tail : Bits) : readBank H (bank f ++ tail) = f := by
  funext i
  have he := rows_decode (xs := List.ofFn f) (fn := writeWord)
    (read := readField H) List.length_ofFn (fun _ _ ↦ digits_length ..)
    (fun x _ ↦ read_field x) tail
  unfold readBank bank
  rw [he, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

structure Instance (H : Nat) where
  a : Bank H
  p : Bank H
  x : Bank H
  y : Bank H

def pack (z : Instance H) := bank z.a ++ (bank z.p ++ (bank z.x ++ bank z.y))

def parse (H : Nat) (xs : Bits) : Instance H :=
  let ps := xs.drop (width H)
  let xs' := ps.drop (width H)
  ⟨readBank H xs, readBank H ps, readBank H xs', readBank H (xs'.drop (width H))⟩

theorem pack_length (z : Instance H) : (pack z).length = inputs H := by
  simp only [pack, List.length_append, bank_length, inputs]
  omega

theorem parse_pack (z : Instance H) : parse H (pack z) = z := by
  have last : readBank H (bank z.y) = z.y := by simpa using read_bank z.y []
  simp only [parse, pack, List.drop_left' (bank_length _), read_bank, last]

def Routes (z : Instance H) : Prop :=
  ∀ j, z.a (z.p j) = j ∧ z.x (z.p j) = z.y j

def check (H : Nat) (xs : Bits) :=
  let z := parse H xs
  (List.finRange (2 ^ H)).all fun j ↦ z.a (z.p j) == j && z.x (z.p j) == z.y j

theorem check_iff (xs : Bits) : check H xs = true ↔ Routes (parse H xs) := by
  simp only [check, List.all_eq_true, List.mem_finRange, Bool.and_eq_true, beq_iff_eq,
    forall_const, Routes]

theorem check_pack (z : Instance H) : check H (pack z) = true ↔ Routes z := by
  rw [check_iff, parse_pack]

/-- Every input satisfying the address equalities has a unique receiver address
at each sender. No separate permutation certificate is needed. -/
theorem inverse {z : Instance H} (h : Routes z) :
    ∀ i, z.p (z.a i) = i := by
  have hp : Function.Injective z.p := fun x y eq ↦
    (h x).1.symm.trans ((congrArg z.a eq).trans (h y).1)
  have hs : Function.Surjective z.p := by
    exact Finite.surjective_of_injective hp
  intro i
  obtain ⟨j, rfl⟩ := hs i
  rw [(h j).1]

/-- A positive answer certifies existence of an exact test. The negative
answer covers all possible private-input counts, syntactic gates and wires. -/
theorem decide_exact (H cap : Nat) :
    search (inputs H) cap (check H) = true ↔
      ∃ (r : Nat) (c : Research.B2.Circuit (inputs H + r)),
        inputs H + r + c.cost ≤ cap ∧ ∀ x : Bits, x.length = inputs H →
          (run (inputs H) r c x = true ↔ Routes (parse H x)) := by
  rw [search_iff]
  unfold Feasible Exact
  constructor
  · rintro ⟨r, c, hb, hv⟩
    exact ⟨r, c, hb, fun x hx ↦ by rw [hv x hx, check_iff]⟩
  · rintro ⟨r, c, hb, hv⟩
    refine ⟨r, c, hb, ?_⟩
    intro x hx
    apply Bool.eq_iff_iff.mpr
    rw [hv x hx, check_iff]

end SuperlinearMcsp.Router
