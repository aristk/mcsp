/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.XorNetwork
import SuperlinearMcsp.BatchNode

/-!
# Sending all prescribed copies with multiplicity one

For fixed local choices, the sending equations uniquely specify all
message wires. Receivers may ignore an arbitrary subset. This includes
the unused masks for a predecessor check and empty messages.
-/

noncomputable section

namespace SuperlinearMcsp.XorNetwork

open Router
open scoped Classical

variable {X M U R : Type} {ℓ : ℕ}

abbrev Bus (X : Type) := X → Bool

def data (v : Bus (Interface X M)) := fun i ↦ v (.inl i)
def sent (v : Bus (Interface X M)) := fun m ↦ v (.inr (.inl m))
def seen (v : Bus (Interface X M)) := fun m ↦ v (.inr (.inr m))

variable (d : M → Word ℓ) (send : Bus X → U → Bus M)
  (test : Bus X → U → Bus M → R)

def output (x : Bus (Word ℓ × X)) (u : Word ℓ → U) : Bus (Word ℓ × M) :=
  fun p ↦ send (fun i ↦ x (p.1,i)) (u p.1) p.2

def incoming (x : Bus (Word ℓ × X)) (u : Word ℓ → U) (i : Word ℓ) : Bus M :=
  fun m ↦ output send x u (ShiftLeg.xor i (d m),m)

theorem sent_iff (x : Bus (Word ℓ × X)) (u : Word ℓ → U) (z : Bus (Word ℓ × M)) :
    (∀ i, sent (panel d i x z) = send (data (panel d i x z)) (u i)) ↔ z = output send x u :=
  ⟨fun h ↦ funext fun v ↦ congrFun (h v.1) v.2,by rintro rfl; exact fun _ ↦ rfl⟩

variable [Fintype U] [CommRing R] [Fintype M]

def block (v : Bus (Interface X M)) : R :=
  ∑ u, if sent v = send (data v) u then test (data v) u (seen v) else 0

def distributed (x : Bus (Word ℓ × X)) : R :=
  ∑ u : Word ℓ → U, ∏ i : Word ℓ, test (fun a ↦ x (i,a)) (u i) (incoming d send x u i)

theorem contract_eq (x : Bus (Word ℓ × X)) :
    contract d (block send test) x = distributed d send test x := by
  let f (z : Bus (Word ℓ × M)) (i : Word ℓ) (u : U) :=
    if sent (panel d i x z) = send (data (panel d i x z)) u then
      test (data (panel d i x z)) u (seen (panel d i x z)) else 0
  have he (z : Bus (Word ℓ × M)) :
      (∏ i, block send test (panel d i x z)) = ∑ u : Word ℓ → U, ∏ i, f z i (u i) :=
    Fintype.prod_sum (f z)
  unfold contract distributed
  simp only [he]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro u
  have hu (z : Bus (Word ℓ × M)) :
      (∏ i, f z i (u i)) = if z = output send x u then
        ∏ i, test (data (panel d i x z)) (u i) (seen (panel d i x z)) else 0 := by
    unfold f
    simp only [Subcalls.prod_filter,sent_iff]
  simp only [hu,Fintype.sum_ite_eq']
  rfl

end SuperlinearMcsp.XorNetwork
