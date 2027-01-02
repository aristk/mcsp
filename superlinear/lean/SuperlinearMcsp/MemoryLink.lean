/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.MessageGraph
import SuperlinearMcsp.ProgramBlock

/-!
# The messages exchanged by one block of the RAM verifier

The state and the last access key are copied to all carry masks.
The local sort uses one mask per position, and each sorted run is
sent by its run index. The address maps never leave a block.
-/

noncomputable section

namespace SuperlinearMcsp.MemoryLink

open ParityCost XorNetwork Router BoundaryMasks AccessKeys AccessPins ThreeStage

variable {α : Type} {ℓ s t b k a : ℕ}

abbrev Messages (α : Type) (ℓ s t b : ℕ) :=
  (Fin ℓ → α) × (Fin ℓ → Key b) × (Fin s → Key b) × (Fin t → Word ℓ → WithTop (Key b))

abbrev pins (P : Ports α) (ℓ s t b : ℕ) :=
  (P.family (Fin ℓ)).pair (((key b).family (Fin ℓ)).pair
    (((key b).family (Fin s)).pair (((padded b).family (Word ℓ)).family (Fin t))))

def exchange : Exchange ℓ (Messages α ℓ s t b) :=
  joinRows (shiftRows boundary) (joinRows (shiftRows boundary)
    (joinRows (shiftRows (ThreeStage.mask ℓ)) (parallelRows (shiftRows id))))

def bits (ℓ s t b k : ℕ) :=
  ℓ*k + (ℓ*(4*b) + (s*(4*b) + t*(2^ℓ*(4*b+1))))

def readCost (ℓ t b a : ℕ) := ℓ*a + t*(2^ℓ*(4*b))

theorem link {P : Ports α} (hp : Codec P k a) :
    Nonempty (Link (pins P ℓ s t b) exchange (bits ℓ s t b k) (readCost ℓ t b a)) := by
  obtain ⟨step⟩ := shift hp (boundary (ℓ := ℓ))
  obtain ⟨last⟩ := shift (Codec.key b) (boundary (ℓ := ℓ))
  obtain ⟨localKeys⟩ := shift (Codec.key b) (ThreeStage.mask ℓ (s := s))
  obtain ⟨runs⟩ := shift (Codec.padded b) (id : Word ℓ → Word ℓ)
  have he := step.pair (last.pair (localKeys.pair (runs.parallel (Fin t))))
  simp only [Fintype.card_fin,Nat.mul_zero,zero_add] at he
  exact ⟨he⟩

def pack (f : α) (last : Key b) (x : Fin s → Key b)
    (r : Word ℓ → Padding.Row t (Key b)) : Messages α ℓ s t b :=
  (fun _ ↦ f, fun _ ↦ last, x, fun j d ↦ r d j)

theorem exchange_pack (f : Word ℓ → α) (last : Word ℓ → Key b)
    (x : Data ℓ s (Key b)) (r : Runs ℓ t (Key b)) (i : Word ℓ) :
    exchange (fun j ↦ pack (f j) (last j) (fun d ↦ x (j,d)) (r j)) i =
      (fun d ↦ f (ShiftLeg.xor i (boundary d)), fun d ↦ last (ShiftLeg.xor i (boundary d)),
       (fun d ↦ x ((middle ℓ s).symm (i,d))), fun j d ↦ jump r i d j) := rfl

end SuperlinearMcsp.MemoryLink
