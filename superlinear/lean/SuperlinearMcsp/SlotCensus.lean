/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.CrossFrame
import SuperlinearMcsp.Occupancy

/-!
# Counting all incidences of the new graph

The argument uses arbitrary vertex weights. It therefore counts both
ports even on a self-loop and is insensitive to parallel edges.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Energy GlobalDecompose
open scoped Classical

variable {V E A : Type} {q g t d : ℕ}

def center (d : ℕ) (move : Bool) := if move then 0 else 2 * longSlots d

def far (d : ℕ) (move : Bool) := if move then 2*mStar d else longSlots d + sideSlots d

theorem channel_mass (he : 2 ∣ d) (move : Bool) (O X Y : A) (f : A → ℕ) :
    (∑ c : Channel d, ∑ k, f (channelLeg move O X Y c k)) =
    center d move * f O + far d move * (f X + f Y) := by
  cases move
  · simp [channelLeg,center,far,Fintype.sum_sum_type,Fin.sum_univ_two]
    ring
  · simp only [channelLeg,ite_true,Fin.sum_univ_two,between_zero,between_one,
      Finset.sum_const,Finset.card_univ,channel_card he,smul_eq_mul,center,far,zero_mul,zero_add]

theorem channel_total (he : 2 ∣ d) (move : Bool) :
    center d move + 2 * far d move = 4 * mStar d := by
  have hh := sizes he
  cases move <;> simp only [center,far,Bool.false_eq_true,ite_false,ite_true] <;> omega

theorem coefficient (hd : 1 ≤ d) (he : 2 ∣ d) (move : Bool) :
    Fintype.card (PairRef d) * center d move + far d move * ((d-1)*d) =
    2 * mStar d * ((d-1)*d) := by
  have hp := pair_card hd
  calc
    _ = Fintype.card (PairRef d) * (center d move + 2 * far d move) := by
      rw [← hp]; ring
    _ = _ := by rw [channel_total he,← hp]; ring

variable [Fintype V] (G : Shape V E g d)

theorem diagonal_mass (f : Group g V → ℕ) :
    (∑ z : Diagonal (Group g V) d, ∑ k, f (diagonalLeg G z k)) =
      2 * mStar d * d * ∑ O, f O := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [diagonalLeg,Fin.sum_univ_two,between_zero,between_one,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul,← Finset.mul_sum,
    Finset.sum_add_distrib,G.go_sum]
  ring

omit [Fintype V] in
theorem at_center (hd : 1 ≤ d) (he : 2 ∣ d) (move : Bool) (O : Group g V)
    (f : Group g V → ℕ) :
    (∑ ij : PairRef d, ∑ c, ∑ k, f (pairLeg G move ((O,ij),c) k)) =
    Fintype.card (PairRef d) * (center d move * f O) +
      far d move * ((d-1) * ∑ i, f (G.go O i)) := by
  have h (ij : PairRef d) :
      (∑ c, ∑ k, f (pairLeg G move ((O,ij),c) k)) =
        center d move * f O + far d move * (f (G.go O ij.1.1) + f (G.go O ij.1.2)) := by
    dsimp only [pairLeg]
    rw [channel_mass he,add_comm (f (G.go O ij.1.2))]
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Finset.mul_sum,pair_mass hd (fun i ↦ f (G.go O i))]

theorem pair_mass_total (hd : 1 ≤ d) (he : 2 ∣ d) (move : Bool) (f : Group g V → ℕ) :
    (∑ z : PairFields (Group g V) d, ∑ k, f (pairLeg G move z k)) =
      2 * mStar d * ((d-1)*d) * ∑ O, f O := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [at_center G hd he,Finset.sum_add_distrib,← Finset.mul_sum,G.go_sum]
  rw [← coefficient hd he move]
  ring

theorem diagonal_regular :
    (diagonalFrame G).Regular (2 * mStar d * d) :=
  fun f ↦ diagonal_mass G (fun O ↦ f O.2)

theorem pair_regular (hd : 1 ≤ d) (he : 2 ∣ d) (move : Bool) :
    (pairFrame G move).Regular (2 * mStar d * ((d-1)*d)) :=
  fun f ↦ pair_mass_total G hd he move (fun O ↦ f O.2)

abbrev StepBase (V E : Type) (d : ℕ) :=
  MonoBase d E ⊕ Diagonal V d ⊕ PairFields V d

abbrev StepFields (V E : Type) (q g d : ℕ) :=
  Mono q d E ⊕ Diagonal (Group g V) d ⊕ PairFields (Group g V) d

variable (A : Shape V E q d) (u : q = g + t) (hd : 2^t = d)

def frame (move : Bool) : Frame V (StepBase V E d) (StepFields V E q g d) g :=
  (monoFrame A u hd move).merge <|
    (diagonalFrame (A.reduced u)).merge (pairFrame (A.reduced u) move)

theorem all_slots [Fintype E] (he : 2 ∣ d) (move : Bool) :
    (frame A u hd move).Regular (nextDegree d) := by
  have hp : 1 ≤ d := by rw [← hd]; exact Nat.two_pow_pos _
  have hn : nextDegree d = 2 * mStar d * d^2 +
      (2 * mStar d * d + 2 * mStar d * ((d-1)*d)) := by
    unfold nextDegree groupFactor
    have h : d + (d-1)*d = d^2 := by
      rw [add_comm,← Nat.succ_mul, Nat.succ_eq_add_one,Nat.sub_add_cancel hp,pow_two]
    rw [← mul_add,h]
    ring
  rw [hn]
  exact (mono_regular A u hd move).merge <| (diagonal_regular (A.reduced u)).merge <|
    pair_regular (A.reduced u) hp he move

end SuperlinearMcsp.RegularNetwork.Shape.Paint
