/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.VerifierGraph
import SuperlinearMcsp.BundleRules

/-!
# Numbering the base graph without retaining arbitrary vertex and edge types
-/

noncomputable section

namespace SuperlinearMcsp.BlockImage

open FactorNet XorNetwork ShiftLeg Router VerifierGraph VerifierPanel
open scoped Classical

variable {X M E : Type} {ℓ H r m : ℕ}

abbrev Source (X : Type) (ℓ r : ℕ) := X ⊕ Fin r × Word ℓ
abbrev Row (X : Type) (ℓ r : ℕ) := BundleRules.Table × (Fin 3 → Option (Source X ℓ r))
abbrev Rows (X : Type) (ℓ m r : ℕ) := Fin m → Row X ℓ r

def src (d : M → Word ℓ) (e : M ⊕ E ≃ Fin r) : Interface X M ⊕ E → Source X ℓ r
  | .inl (.inl x) => .inl x
  | .inl (.inr (.inl i)) => .inr (e (.inl i),0)
  | .inl (.inr (.inr i)) => .inr (e (.inl i),d i)
  | .inr i => .inr (e (.inr i),0)

def row (d : M → Word ℓ) (e : M ⊕ E ≃ Fin r)
    (a : Cell (Interface X M ⊕ E) (ZMod 2)) : Row X ℓ r :=
  (fun h ↦ a.factor (fun i ↦ h (i.castLE a.degree)),
    fun k ↦ if h : k.val < a.size then some (src d e (a.port ⟨k.val,h⟩)) else none)

def lifted (e : M ⊕ E ≃ Fin r) : (Word ℓ × M) ⊕ (Word ℓ × E) ≃ Word ℓ × Fin r :=
  (Equiv.prodSumDistrib _ _ _).symm.trans (Equiv.prodCongr (Equiv.refl _) e)

def read (x : Word ℓ × X → Bool) (z : Word ℓ × Fin r → Bool) (i : Word ℓ) :
    Source X ℓ r → Bool
  | .inl a => x (i,a)
  | .inr (j,b) => z (xor i b,j)

def value (x : Word ℓ × X → Bool) (z : Word ℓ × Fin r → Bool)
    (i : Word ℓ) (a : Row X ℓ r) :=
  a.1 (fun k ↦ ((a.2 k).map (read x z i)).getD false)

theorem read_src (d : M → Word ℓ) (e : M ⊕ E ≃ Fin r)
    (x : Word ℓ × X → Bool) (z : Word ℓ × Fin r → Bool)
    (i : Word ℓ) (u : Interface X M ⊕ E) :
    read x z i (src d e u) = Sum.elim x (z ∘ lifted e) (pins d i u) := by
  rcases u with (u|u|u)|u <;> simp only [src,read,xor_zero] <;> rfl

theorem row_eval (d : M → Word ℓ) (e : M ⊕ E ≃ Fin r)
    (x : Word ℓ × X → Bool) (z : Word ℓ × Fin r → Bool)
    (i : Word ℓ) (a : Cell (Interface X M ⊕ E) (ZMod 2)) :
    value x z i (row d e a) = (a.map (pins d i)).eval (Sum.elim x (z ∘ lifted e)) := by
  unfold value row Cell.eval Cell.map
  apply congrArg a.factor
  funext k
  simp only [Fin.val_castLE,k.isLt,↓reduceDIte,Option.map_some,Option.getD_some,read_src]
  rfl

def denote (A : Rows X ℓ m r) (x : Word ℓ × X → Bool) : ZMod 2 :=
  ∑ z : Word ℓ × Fin r → Bool, ∏ i : Word ℓ × Fin m, value x z i.1 (A i.2)

end SuperlinearMcsp.BlockImage
