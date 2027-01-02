/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Realizations of the two bundle terms

The equality checks compare x with z and s with t. At stay the center
holds z and t. At move these fields join s and x respectively.
-/

namespace SuperlinearMcsp

namespace PairProtocol

abbrev Bits (a : ℕ) := Fin a → Bool

def toX (high : Bool) (a b v : ℕ) := if high then a - 24 * (min a b / v) else a
def toY (high : Bool) (a b v : ℕ) := if high then b - min a b / v else b
def direct (high : Bool) (a b v : ℕ) := if high then 24 * (min a b / v) else 0
def across (high : Bool) (a b v : ℕ) := if high then a+b else a+b - min a b / v

abbrev Value (R : Type) (a b : ℕ) := Bits a → Bits b → Bits a → Bits b → R

variable {R : Type} [CommSemiring R] {a b : ℕ}

def Stay (v : ℕ) (h : Bool) (term : Value R a b) : Prop :=
  ∃ (X : Bits a → Bits (toX h a b v) → Bits (direct h a b v) → R)
    (Y : Bits b → Bits (toY h a b v) → Bits (direct h a b v) → R)
    (O : Bits a → Bits b → Bits (toX h a b v) → Bits (toY h a b v) → R),
    ∀ x s z t, (∑ i, ∑ j, ∑ k, X x i k * Y s j k * O z t i j) = term x s z t

def Move (v : ℕ) (h : Bool) (term : Value R a b) : Prop :=
  ∃ (X : Bits a → Bits b → Bits (across h a b v) → R)
    (Y : Bits b → Bits a → Bits (across h a b v) → R),
    ∀ x s z t, (∑ i, X x t i * Y s z i) = term x s z t

end PairProtocol

open PairProtocol

def PairProtocol (R : Type) [CommSemiring R] (v : ℕ) : Prop :=
  ∀ a b, ∃ term : Bool → Value R a b,
    (∀ x s z t, term true x s z t + term false x s z t =
      if x = z ∧ s = t then 1 else 0) ∧
    (∀ h, Stay v h (term h)) ∧ (∀ h, Move v h (term h))

end SuperlinearMcsp
