/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleIndex
import SuperlinearMcsp.BundleEnds

/-!
# Grouping equal copies at the start of §9

One field is guessed per bundled edge. At the second endpoint the
high part of a mask selects an edge and the low part selects a bit
of its field. The product at a bundled vertex uses only its own ports.
-/

noncomputable section

namespace SuperlinearMcsp.Bundles

open XorNetwork ShiftLeg Router FactorNet BundleEnds
open scoped Classical

variable {X M E R : Type} {ℓ p w : ℕ}

abbrev Assignment (p w : ℕ) (M E : Type) := Word p × (M ⊕ E) → Word w → Bool
abbrev Original (ℓ : ℕ) (M E : Type) := (Word ℓ × M) ⊕ (Word ℓ × E) → Bool

variable (h : ℓ = p+w)

def unbundle (z : Assignment p w M E) (i : Word ℓ) (e : M ⊕ E) : Bool :=
  let ij := (BundleIndex.join h).symm i
  z (ij.1,e) ij.2

def assignments : Assignment p w M E ≃ Original ℓ M E where
  toFun z := Sum.elim (fun a ↦ unbundle h z a.1 (.inl a.2))
    (fun a ↦ unbundle h z a.1 (.inr a.2))
  invFun u := fun a j ↦
    let i := BundleIndex.join h (a.1,j)
    Sum.elim (fun m ↦ u (.inl (i,m))) (fun e ↦ u (.inr (i,e))) a.2
  left_inv := by
    intro z
    funext a j
    rcases a with ⟨i,m|e⟩ <;> simp [unbundle]
  right_inv := by
    intro u
    funext a
    rcases a with ⟨i,m⟩|⟨i,e⟩ <;> simp [unbundle]

variable (d : M → Word ℓ)

def mask (e : M ⊕ E) : Address p w :=
  (BundleIndex.join h).symm (Sum.elim d (fun _ ↦ 0) e)

def source (i : Word p) (e : M ⊕ E) (k : Fin 2) : Word p :=
  if k = 0 then i else xor i (mask h d e).1

def digit (j : Word w) (e : M ⊕ E) (k : Fin 2) : Word w :=
  if k = 0 then j else xor j (mask h d e).2

def atEnd (x : Word ℓ × X → Bool) (z : Assignment p w M E)
    (i : Word p) (j : Word w) : End X M E → Bool
  | .inl a => x (BundleIndex.join h (i,j),a)
  | .inr (e,k) => z (source h d i e k,e) (digit h d j e k)

theorem read (x : Word ℓ × X → Bool) (z : Assignment p w M E)
    (i : Word p) (j : Word w) (u : End X M E) :
    atEnd h d x z i j u =
      Sum.elim x (assignments h z) (pins d (BundleIndex.join h (i,j)) (label u)) := by
  rcases u with a|⟨m|e,k⟩
  · rfl
  · by_cases hk : k = 0 <;>
      simp [atEnd,source,digit,hk,mask,label,pins,assignments,unbundle,BundleIndex.split_shift]
  · simp [atEnd,source,digit,mask,label,pins,assignments,unbundle,BundleIndex.split_zero]

variable [Fintype X] [Fintype M] (D : Net (Interface X M) R) [CommSemiring R]

def value (x : Word ℓ × X → Bool) (z : Assignment p w M D.E) (i : Word p) (v : D.V) : R :=
  ∏ j : Word w, (D.cell v).factor (fun k ↦ atEnd h d x z i j (index D ⟨v,k⟩))

theorem eval (x : Word ℓ × X → Bool) :
    (lift d D).eval x = ∑ z : Assignment p w M D.E, ∏ i, ∏ v, value h d D x z i v := by
  unfold Net.eval lift
  dsimp only
  let _ : DecidableEq ((Word ℓ × M) ⊕ (Word ℓ × D.E)) := fun _ _ ↦ Classical.propDecidable _
  rw [← Equiv.sum_comp (assignments h)]
  refine Fintype.sum_congr _ _ fun z ↦ ?_
  rw [Fintype.prod_prod_type, ← Equiv.prod_comp (BundleIndex.join h),Fintype.prod_prod_type]
  refine Fintype.prod_congr _ _ fun i ↦ ?_
  rw [Finset.prod_comm]
  refine Fintype.prod_congr _ _ fun v ↦ Fintype.prod_congr _ _ fun j ↦ ?_
  rw [Cell.map_eval,Cell.eval]
  congr 1
  funext k
  rw [read,index_label]
  rfl

end SuperlinearMcsp.Bundles
