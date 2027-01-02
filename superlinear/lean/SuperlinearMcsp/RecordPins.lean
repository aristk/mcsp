/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Alphabet
import SuperlinearMcsp.CircuitCalls

/-!
# The primary inputs of a single few-error circuit

There are two banks of h-bit addresses, two data strings and five
missing strings. Each packing is a bijection. No padding or irrelevant
input bits are available to multiply the number of completions.
-/

noncomputable section

namespace SuperlinearMcsp.RecordPins

open Splice Records Wires
open Research.WireBuild (bit val)
open scoped Classical

abbrev Key (h : ℕ) := Fin (2^h)
abbrev Pos (h w : ℕ) := Fin (2^h*w)
abbrev Pins (h w : ℕ) := (Bool × Key h × Fin h) ⊕ Fin 7 × Pos h w
abbrev Data (h w : ℕ) := Input (Pos h w) (Key h) × Missing (Pos h w)
abbrev count (h w : ℕ) := Fintype.card (Pins h w)

theorem count_eq (h w : ℕ) : count h w = 2 * 2^h * h + 7 * (2^h*w) := by
  simp [count, Pins, Key, Pos, mul_assoc]

abbrev BinaryAddress (h : ℕ) := Cube (Fin h)

variable {h w : ℕ}

def addressEquiv (h : ℕ) : Key h ≃ BinaryAddress h :=
  Equiv.ofBijective (address (2^h) h le_rfl) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨(address (2^h) h le_rfl).injective, by simp [Key, BinaryAddress]⟩)

def bank (d : Data h w) : Fin 7 → Cube (Pos h w) :=
  ![d.1.data.1, d.1.data.2, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2]

def put (d : Data h w) : Pins h w → Bool
  | .inl (b,i,j) => bit (addressEquiv h (if b then d.1.a i else d.1.p i) j)
  | .inr (l,i) => bit (bank d l i)

def readName (x : Pins h w → Bool) (b : Bool) (i : Key h) :=
  (addressEquiv h).symm (fun j ↦ val (x (.inl (b,i,j))))

def readString (x : Pins h w → Bool) (l : Fin 7) (i : Pos h w) :=
  val (x (.inr (l,i)))

def get (x : Pins h w → Bool) : Data h w :=
  let v := readString x
  (⟨readName x true, readName x false, (v 0, v 1)⟩, v 2, v 3, v 4, v 5, v 6)

theorem get_put (d : Data h w) : get (put d) = d := by
  have hn (b : Bool) (i : Key h) :
      readName (put d) b i = if b then d.1.a i else d.1.p i := by
    simp [readName, put, Research.WireBuild.left]
  have hs (l : Fin 7) : readString (put d) l = bank d l :=
    funext fun _ ↦ Research.WireBuild.left _
  have ha : readName (put d) true = d.1.a := funext fun i ↦ hn true i
  have hp : readName (put d) false = d.1.p := funext fun i ↦ hn false i
  simp only [get, hs, ha, hp]
  rfl

theorem put_get (x : Pins h w → Bool) : put (get x) = x := by
  funext i
  rcases i with ⟨b,i,j⟩ | ⟨l,i⟩
  · cases b <;> simp [put, get, readName, Research.WireBuild.right]
  · have hs : bank (get x) l = readString x l := by fin_cases l <;> rfl
    simp only [put, hs, readString, Research.WireBuild.right]

def packing (h w : ℕ) : Data h w ≃ Env (count h w) where
  toFun d := put d ∘ (Fintype.equivFin (Pins h w)).symm
  invFun x := get (x ∘ Fintype.equivFin (Pins h w))
  left_inv d := by simp [Function.comp_def, get_put]
  right_inv x := by funext i; simp [put_get]

def take (h w : ℕ) (x : Env (count h w)) : Data h w := (packing h w).symm x

def labels (h w : ℕ) (hw : h ≤ w) :=
  address (2^h) w (Nat.pow_le_pow_right (by decide) hw)

end SuperlinearMcsp.RecordPins
