/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.MonoFrame
import SuperlinearMcsp.PairMass

/-!
# Numbering the diagonal slots and the three channels for each pair

All slots are present before the choice of a summand of the wire
identity. A move redirects every channel between the two neighbors
and empties the diagonal slots. Equal neighbors keep distinct ports.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router Energy GlobalDecompose
open scoped Classical

variable {V E F A B C : Type} {g d : ℕ}

namespace Frame

def merge (S : Frame V F A g) (T : Frame V E B g) : Frame V (F ⊕ E) (A ⊕ B) g where
  number := (Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr S.number T.number)
  leg := Sum.elim S.leg T.leg
  uniform := by
    rintro a (x|y) k
    · exact S.uniform a x k
    · exact T.uniform a y k

theorem Regular.merge [Fintype V] [Fintype A] [Fintype B] {a b : ℕ}
    {S : Frame V F A g} {T : Frame V E B g} (hS : S.Regular a) (hT : T.Regular b) :
    (S.merge T).Regular (a+b) := by
  intro f
  rw [Fintype.sum_sum_type,add_mul,← hS f,← hT f]
  rfl

end Frame

namespace Paint

def between (x y : A) (k : Fin 2) := if k = 0 then x else y

@[simp] theorem between_zero (x y : A) : between x y 0 = x := rfl
@[simp] theorem between_one (x y : A) : between x y 1 = y := rfl

theorem between_map (f : A → B) (x y : A) (k : Fin 2) :
    between (f x) (f y) k = f (between x y k) := by unfold between; split <;> rfl

variable (G : Shape V E g d)

def diagonalLeg (z : Diagonal (Group g V) d) : Fin 2 → Group g V :=
  between z.1.1 (G.go z.1.1 z.1.2)

def diagonalFrame : Frame V (Diagonal V d) (Diagonal (Group g V) d) g where
  number := (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))
  leg := diagonalLeg G
  uniform := by
    rintro a ⟨⟨v,j⟩,r⟩ k
    change between (a,v) (G.go (a,v) j) k =
      translate a (between (0,v) (G.go (0,v) j) k)
    rw [← between_map (translate a), ← G.translate_go,translate_from]

def longSlots (d : ℕ) := 3 * (mStar d / 4)

def sideSlots (d : ℕ) := mStar d / 2

abbrev Channel (d : ℕ) := Fin (longSlots d) ⊕ Fin (longSlots d) ⊕ Fin (sideSlots d)

theorem sizes (he : 2 ∣ d) : longSlots d + longSlots d + sideSlots d = 2 * mStar d := by
  have hm : 4 ∣ mStar d := by
    obtain ⟨a,rfl⟩ := he
    exact ⟨2*a^2,by unfold mStar; ring⟩
  unfold longSlots sideSlots
  omega

theorem channel_card (he : 2 ∣ d) : Fintype.card (Channel d) = 2 * mStar d := by
  simp only [Channel,Fintype.card_sum,Fintype.card_fin,← Nat.add_assoc,sizes he]

def moveIndex (he : 2 ∣ d) : Channel d ≃ Fin (2*mStar d) :=
  Fintype.equivFinOfCardEq (channel_card he)

def channelLeg (move : Bool) (O X Y : A) (c : Channel d) : Fin 2 → A :=
  if move then between X Y
  else Sum.elim (fun _ ↦ between X O)
    (Sum.elim (fun _ ↦ between Y O) (fun _ ↦ between X Y)) c

theorem channel_map (f : A → B) (move : Bool) (O X Y : A) (c : Channel d) (k : Fin 2) :
    channelLeg move (f O) (f X) (f Y) c k = f (channelLeg move O X Y c k) := by
  rcases c with _|(_|_) <;> cases move <;> exact between_map _ _ _ _

abbrev PairFields (A : Type) (d : ℕ) := PairKey A d × Channel d

def pairLeg (move : Bool) (z : PairFields (Group g V) d) : Fin 2 → Group g V :=
  channelLeg move z.1.1 (G.go z.1.1 z.1.2.1.2) (G.go z.1.1 z.1.2.1.1) z.2

def pairFrame (move : Bool) : Frame V (PairFields V d) (PairFields (Group g V) d) g where
  number := (Equiv.prodAssoc _ _ _).symm.trans
    (Equiv.prodCongr (Equiv.prodAssoc _ _ _).symm (Equiv.refl _))
  leg := pairLeg G move
  uniform := by
    rintro a ⟨⟨v,ij⟩,c⟩ k
    change channelLeg move (a,v) (G.go (a,v) ij.1.2) (G.go (a,v) ij.1.1) c k =
      translate a (channelLeg move (0,v) (G.go (0,v) ij.1.2) (G.go (0,v) ij.1.1) c k)
    rw [← channel_map (translate a),← G.translate_go,← G.translate_go,translate_from]

end Paint

end SuperlinearMcsp.RegularNetwork.Shape
