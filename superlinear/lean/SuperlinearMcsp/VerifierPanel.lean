/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LocalVerifier
import SuperlinearMcsp.VerifierTotal

/-!
# The external inputs and private assignments of a single repeated block

Only the index and the block's own part of the RAM input are external.
All outgoing data are determined by these inputs and the local assignment.
-/

noncomputable section

namespace SuperlinearMcsp.VerifierPanel

open Execution ChoiceTape BoundedRam Router XorNetwork
open ParityCost LocalVerifier ScheduledRam VerifierTotal
open scoped Classical

variable {σ : Type} {ℓ H a : ℕ}

abbrev Input (ℓ H : ℕ) := Fin ℓ ⊕ Fin (given H)
abbrev Entry (ℓ H : ℕ) := Bus (Input ℓ H)
abbrev Sorting (ℓ H a : ℕ) := SortBlock.Piece ℓ (blockSize H) (runs ℓ H) (a+1)
abbrev Assignment (σ : Type) (ℓ H a : ℕ) :=
  Bool × State σ × TickCost.Choices a (ticks H) × Sorting ℓ H a
abbrev Message (σ : Type) (ℓ H a : ℕ) := Carry σ ℓ (blockSize H) (runs ℓ H) (a+1)
abbrev Check (ℓ H a : ℕ) := Replay ℓ (blockSize H) (a+1)
abbrev History (σ : Type) (ℓ H a : ℕ) :=
  Guesses H (2^ℓ) a × (Word ℓ → Bool) × Values σ ℓ × Observations ℓ H a × Certificate ℓ H a

def label (u : Entry ℓ H) : Word ℓ := (asBits ℓ).symm (u ∘ Sum.inl)

def input (x : Fin (2^ℓ * given H) → Bool) (i : Word ℓ) : Entry ℓ H :=
  Sum.elim (asBits ℓ i) (rowOf x i)

theorem label_input (x : Fin (2^ℓ * given H) → Bool) (i : Word ℓ) :
    label (input x i) = i := (asBits ℓ).symm_apply_apply _

def data (u : Entry ℓ H) (z : Assignment σ ℓ H a) :
    TickCost.Line σ a (given H) (ticks H) := (u ∘ Sum.inr, z.2.1,z.2.2.1)

variable (p : Code σ) (q : State σ) (x : Fin (2^ℓ * given H) → Bool)
  (z : Guesses H (2^ℓ) a) (hH : 4 ≤ H) (hℓ : 2*ℓ+1 ≤ H)

def compute (u : Entry ℓ H) (v : Assignment σ ℓ H a) :
    Node σ ℓ (blockSize H) (runs ℓ H) (a+1) :=
  let step := TickCost.service p (label u) (data u v) (sizes hH)
  (label u, v.1, v.2.1, step.1, step.2,v.2.2.2)

theorem nonzero (hH : 4 ≤ H) : 0 < blockSize H := by
  have := Nat.two_pow_pos H
  have h := doubled (H := H) (by omega)
  omega

def send (u : Entry ℓ H) (v : Assignment σ ℓ H a) : Message σ ℓ H a :=
  publish (nonzero hH) (compute p hH u v)

def inspect (r : Check ℓ H a) (u : Entry ℓ H) (v : Assignment σ ℓ H a)
    (w : Message σ ℓ H a) :=
  good q (allocation hℓ) r (compute p hH u v) w

def factor (r : Check ℓ H a) (u : Entry ℓ H) (v : Assignment σ ℓ H a)
    (w : Message σ ℓ H a) : ZMod 2 := if inspect p q hH hℓ r u v w then 1 else 0

def partition (σ : Type) (ℓ H a : ℕ) :
    History σ ℓ H a ≃ (Word ℓ → Assignment σ ℓ H a) where
  toFun u i := (u.2.1 i,u.2.2.1 i,rowOf u.1 i,SortBlock.spread u.2.2.2 i)
  invFun v := (fun j ↦ (v (finProdFinEquiv.symm j).1).2.2.1 (finProdFinEquiv.symm j).2,
    fun i ↦ (v i).1,fun i ↦ (v i).2.1,SortBlock.spread.symm (fun i ↦ (v i).2.2.2))
  left_inv u := by
    refine Prod.ext (funext fun j ↦ ?_) (Prod.ext rfl (Prod.ext rfl ?_))
    · simp only [rowOf,Prod.mk.eta,Equiv.apply_symm_apply]
    · exact SortBlock.spread.symm_apply_apply _
  right_inv v := by
    funext i
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun j ↦ ?_) ?_))
    · simp only [rowOf,Equiv.symm_apply_apply]
    · exact congrFun (SortBlock.spread.apply_symm_apply (fun i ↦ (v i).2.2.2)) i

theorem computed (f : Word ℓ → Bool) (u : Values σ ℓ)
    (v : Observations ℓ H a) (w : Certificate ℓ H a) :
    (fun i ↦ compute p hH (input x i) (partition σ ℓ H a (z,f,u,v,w) i)) =
      scatter f u (exits p z u) (observations p x z hH u) v w := by
  funext i
  simp only [compute,label_input,scatter]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))))
  funext j
  change _ = asKeys (blockSize H) (a+1) (bundle p x z (states p z u))
    (bundle_size p x z hH (states p z u)) (finProdFinEquiv (i,j))
  rw [asKeys_at]
  simp only [bundle,groupLog,chunk,states,BlockControl.finish_at]
  rfl

end SuperlinearMcsp.VerifierPanel
