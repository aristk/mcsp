/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.DisjointSums
import SuperlinearMcsp.PairProtocol

/-!
# Shared strings on an indexed family of wires

The view at an end contains exactly the same word as the view at its
partner. Distinct indices are summed independently. The constructors
for a disjoint sum and for a product of index types preserve this rule.
-/

noncomputable section

namespace SuperlinearMcsp.LocalProduct

open PairProtocol
open scoped Classical

variable {V X R I J : Type} {H : View V X}
variable {L : I → Fin 2 → V} {w : I → ℕ}

abbrev Bus (w : I → ℕ) := (i : I) → Bits (w i)

def visible (L : I → Fin 2 → V) (w : I → ℕ) : View V (Bus w) :=
  fun v x y ↦ ∀ i k, L i k = v → x i = y i

theorem visible_refl (L : I → Fin 2 → V) (w : I → ℕ) (v : V) (x : Bus w) :
    visible L w v x x := fun _ _ _ ↦ rfl

def splitSum (w : I → ℕ) (u : J → ℕ) : Bus (Sum.elim w u) ≃ Bus w × Bus u where
  toFun x := (fun i ↦ x (.inl i), fun j ↦ x (.inr j))
  invFun y := fun
    | .inl i => y.1 i
    | .inr j => y.2 j
  left_inv := by intro x; funext i; cases i <;> rfl
  right_inv _ := rfl

def splitProd (w : I → J → ℕ) :
    Bus (fun x : I × J ↦ w x.1 x.2) ≃ ((i : I) → Bus (w i)) where
  toFun x i j := x (i,j)
  invFun y z := y z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V] [CommSemiring R] [Fintype I] [Fintype J]
variable [DecidableEq I] [DecidableEq J]

abbrev Routes (H : View V X) (L : I → Fin 2 → V) (w : I → ℕ) (f : X → R) :=
  Contract H (visible L w) f

namespace Routes

theorem disjoint {M : J → Fin 2 → V} {u : J → ℕ}
    {f g : X → R} (hf : Routes H L w f) (hg : Routes H M u g) :
    Routes H (Sum.elim L M) (Sum.elim w u) (fun x ↦ f x * g x) := by
  apply (Contract.mul hf hg).reindex (splitSum w u)
  intro v x y he
  exact ⟨fun i k h ↦ he (.inl i) k h,fun j k h ↦ he (.inr j) k h⟩

theorem family (L : I → J → Fin 2 → V) (w : I → J → ℕ)
    (f : I → X → R) (hf : ∀ i, Routes H (L i) (w i) (f i)) :
    Routes H (fun x : I × J ↦ L x.1 x.2) (fun x ↦ w x.1 x.2) (fun x ↦ ∏ i, f i x) := by
  apply (Contract.all (fun i ↦ visible (L i) (w i)) hf).reindex (splitProd w)
  exact fun v x y he i j k h ↦ he (i,j) k h

theorem single (L : I → Fin 2 → V) (w : I → ℕ) (f : I → X → R)
    (hf : ∀ i, Contract H (fun v (x y : Bits (w i)) ↦ ∀ k, L i k = v → x = y) (f i)) :
    Routes H L w (fun x ↦ ∏ i, f i x) :=
  Contract.all (fun i v (x y : Bits (w i)) ↦ ∀ k, L i k = v → x = y) hf

end Routes

end SuperlinearMcsp.LocalProduct
