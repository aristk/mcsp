/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GroupFamily

/-!
# One bit per initial position pays for every pair choice in every round
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E F L M : Type} {p q n g t d D k m v b s l a T : ℕ}

variable {R : Type}

theorem pairs_le (d : ℕ) (hd : 4 ≤ d) :
    Fintype.card (PairRef d) + 1 ≤ groupFactor d := by
  have hh : Fintype.card (PairRef d) ≤ d * d := by
    have hu := Fintype.card_le_of_injective (fun i : PairRef d ↦ i.val) Subtype.val_injective
    simpa only [Fintype.card_prod,Fintype.card_fin] using hu
  rw [groupFactor_eq]
  have h : d*d+1 ≤ 8*d^2 := by nlinarith
  exact (Nat.add_le_add_right hh _).trans (h.trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < d)).trans_eq (by ring)))

variable [Fintype V] [Fintype E] (A : Family R V E p d)

def credit := Fintype.card A.Term * 2 ^ A.positions

omit [Fintype E] in
theorem terms_le : Fintype.card A.Term ≤ A.credit :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem grouped_credit {h : p = q + samples n} (C : ∀ l, (A.graph l).Paint h)
    (u : q = g + t) (hd : 2^t = d) (v : ℕ) (he : 2 ∣ d)
    (S : A.Term → Decisions g d V → Factor g (nextDegree d) V R) (hd₀ : 4 ≤ d)
    (hs : 2^n = 2*d) :
    (A.grouped C u hd v he S).credit ≤ A.credit := by
  have hp : A.positions = Fintype.card (Group g V) * groupFactor d := by
    rw [positions,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      h,u,samples,pow_add,pow_add (2:ℕ) g,pow_add (2:ℕ) 1,pow_add (2:ℕ) n,hd,hs,groupFactor_eq]
    ring
  change Fintype.card (A.Term × Decisions g d V) * 2^Fintype.card (Group g V) ≤ _
  rw [Fintype.card_prod,credit,hp,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [Decisions,Fintype.card_fun,Fintype.card_bool,PairKey,Fintype.card_prod]
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  simpa only [Nat.mul_add,Nat.mul_one,Fintype.card_prod] using
    Nat.mul_le_mul_left (Fintype.card (Group g V)) (pairs_le d hd₀)

end SuperlinearMcsp.RegularNetwork.Family
