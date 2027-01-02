/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WireWords
import SuperlinearMcsp.AppBWitnessMod2
import SuperlinearMcsp.Support
import SuperlinearMcsp.AppBUnread

/-!
# Witness counts and canonical transcripts for the parity reduction
-/

noncomputable section

namespace SuperlinearMcsp.Witness

open Research.B2 Filler

variable {N q k : ℕ}

/-- The verifier is deterministic once all witness bits are fixed. -/
def accepted (V : Circuit (N+q)) (x : Bits N) : Finset (Bits q) :=
  Finset.univ.filter fun z ↦ V.eval (Fin.append x z) = true

/-- Order by the integer represented by the witness bits. -/
def rank (q : ℕ) : Bits q ≃ Fin (2^q) :=
  (ParityCost.bitEquiv q).trans (RecordPins.addressEquiv q).symm

abbrev Slot (q : ℕ) := Bool × Bits q

def valid (s : Finset (Bits q)) (a : Slot q) : Prop :=
  if a.1 then a.2 ∈ s else a.2 = fun _ ↦ false

def link (a b : Slot q) : Prop :=
  b.1 = true → a.1 = true ∧ rank q a.2 < rank q b.2

/-- Nonempty initial segment of strictly increasing witnesses.
All unused slots have one prescribed value. -/
def certificate (s : Finset (Bits q)) (u : Fin (k+1) → Slot q) : Prop :=
  (u 0).1 = true ∧ (∀ i, valid s (u i)) ∧ ∀ i : Fin k, link (u i.castSucc) (u i.succ)

end SuperlinearMcsp.Witness
