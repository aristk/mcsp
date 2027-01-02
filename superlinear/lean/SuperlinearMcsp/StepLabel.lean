/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PairRoles
import SuperlinearMcsp.CompareRule
import SuperlinearMcsp.RecordCode

/-!
# A fixed-width code for every instruction in one grouping step
-/

noncomputable section

namespace SuperlinearMcsp.LocalChart

open Router RegularNetwork RegularNetwork.Shape WordRead GraphPackets LocalProduct
open scoped Classical

variable {V E W A I J U B K L M X R : Type} {p g d D k n b m t : ℕ}


open Energy RegularNetwork.Shape.Paint

def choice (f : ListCode X n) (g : ListCode L t) : ListCode (X ⊕ L) (n+1+(t+1)) :=
  (f.maybe.pair g.maybe).pre (Sum.elim (fun x ↦ (some x,none)) (fun y ↦ (none,some y)))
    (by rintro (x|x) (y|y) <;> simp)

def num (d : ℕ) : ListCode (Fin d) d :=
  ListCode.exists_code (by rw [Fintype.card_fin]; exact Nat.lt_two_pow_self.le) |>.some

def flag : ListCode Bool 1 := (ListCode.bits 1).pre (fun b _ ↦ b)
  (fun _ _ h ↦ congrFun h 0)

def slotCode (k d : ℕ) : ListCode (Slot k d) (k+d) := (num k).pair (num d)

def sizesCode (d b : ℕ) : ListCode (PairDesk.Sizes d b) (2 * mStar d * b) :=
  ((ListCode.word b).array (PairDesk.Row d) (by simp [PairDesk.Row])).pre
    (fun w i ↦ ⟨w.val i,w.property i⟩) (by
      intro x y he
      exact Subtype.ext (funext fun i ↦ congrArg Fin.val (congrFun he i)))

def pairBits (k d D b : ℕ) :=
  (2 * mStar d * b + (1+1) +
    (3 + (2 * mStar d * 2 * (k + d + 1) + 2 * mStar d * (D + 1)))) + 1

def pairCode (k d D b : ℕ) (he : 2 ∣ d) :
    ListCode (PairDesk.Label d b k D) (pairBits k d D b) :=
  let keys := (sizesCode d b).pair (flag.pair flag)
  let inputs := (slotCode k d).maybe.array (PairDesk.Leg d)
    (show Fintype.card _ = 2 * mStar d * 2 from by simp [PairDesk.Leg,PairDesk.Row])
  let outputs := (num D).maybe.array (Channel d) (channel_card he)
  (keys.pair ((num 3).pair (inputs.pair outputs))).maybe

def compareBits (k d D : ℕ) := k + d + (k+d+1+(D+1)) + 1

def compareCode (k d D : ℕ) : ListCode (Option (Compare k d D)) (compareBits k d D) :=
  ((slotCode k d).pair (choice (slotCode k d) (num D))).maybe

abbrev Op (k d D b : ℕ) := Option (Compare k d D) ⊕ PairDesk.Label d b k D

def opBits (k d D b : ℕ) := compareBits k d D + 1 + (pairBits k d D b + 1)

def opCode (k d D b : ℕ) (he : 2 ∣ d) : ListCode (Op k d D b) (opBits k d D b) :=
  choice (compareCode k d D) (pairCode k d D b he)

def instruction {v : ℕ} [CommSemiring R] (P : PairProtocol R v)
    (hd : 4 ≤ d) (he : 2 ∣ d) : Op k d D b → Patch k d D R :=
  Sum.elim (optional (compareRule R)) (PairDesk.run P hd he)

abbrev Program (d b : ℕ) :=
  Slot (groupFactor d) d → Op (groupFactor d) d (nextDegree d) b

def programBits (d b : ℕ) :=
  groupFactor d * d * opBits (groupFactor d) d (nextDegree d) b

def programCode (d b : ℕ) (he : 2 ∣ d) : ListCode (Program d b) (programBits d b) :=
  (opCode (groupFactor d) d (nextDegree d) b he).array _ (by simp [Slot])

end SuperlinearMcsp.LocalChart
