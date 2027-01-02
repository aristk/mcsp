/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WireGroups

/-!
# One numerical contraction on an actual repeated graph

The shift is a function of the old widths only. The bound holds
simultaneously for all choices of the two terms in every pair.
The additive constant depends on the degree, independently of the
base graph, number of copies, widths and prescribed term choices.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape.Paint

open Router Color ColorCoordinates Energy GlobalDecompose GlobalPrice
open scoped Classical

variable {V E : Type} {p d n q g t : ℕ} {S : Shape V E p d} {h : p = q + samples n}

def perWire (d : ℕ) : ℝ :=
  3/2 + (bundleScale d * (2 : ℝ)^60 + 2 * (mStar d : ℝ)) + (2 + 2 * (mStar d : ℝ))

theorem perWire_nonneg (d : ℕ) : 0 ≤ perWire d := by
  have := bundleScale_nonneg d
  unfold perWire
  positivity

def factor (p d : ℕ) : ℝ := ((p:ℝ) * d) ^ (Price.beta - 1)

theorem factor_nonneg (p d : ℕ) : 0 ≤ factor p d := by
  unfold factor
  positivity

theorem factor_count (p d : ℕ) :
    factor p d * ((p:ℝ) * d) = (d:ℝ)^Price.beta * (p:ℝ)^Price.beta := by
  unfold factor
  have hb : Price.beta - 1 + 1 ≠ 0 := by linarith [Price.parameters.1]
  rw [← Real.rpow_add_one' (show 0 ≤ (p:ℝ)*d by positivity) hb,sub_add_cancel,
    Real.mul_rpow (by positivity) (by positivity),mul_comm]

theorem normalized {p d : ℕ} {a b k : ℝ}
    (h : b ≤ Price.rho * a + (p:ℝ)*d*k) :
    factor p d * b ≤ Price.rho * (factor p d * a) +
      ((d:ℝ)^Price.beta * k) * (p:ℝ)^Price.beta := by
  calc
    _ ≤ factor p d * (Price.rho * a + (p:ℝ)*d*k) :=
      mul_le_mul_of_nonneg_left h (factor_nonneg _ _)
    _ = _ := by
      rw [mul_add,← mul_assoc (factor p d) ((p:ℝ)*d),factor_count]
      ring

variable [Fintype V] [Fintype E]
variable (C : S.Paint h) (u : q = g + t) (hd : 2^t = d)

def chosen (w : Width p E) (v : ℕ) (terms : PairKey (Group g V) d → Bool) : ℝ :=
  let W := C.wires u hd
  let a := C.best u hd w
  chosenActualTotal terms d v (monoData d W w a) (diagonalData d W w a)
    (leftData d W w a) (rightData d W w a)

theorem contraction (w : Width p E) (v : ℕ) (terms : PairKey (Group g V) d → Bool)
    (hd₀ : 4 ≤ d) (heven : 2 ∣ d) (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    C.chosen u hd w v terms ≤ Price.rho * (∑ e, slotPower (w e)) +
      (Fintype.card (Word p × E) : ℝ) * perWire d := by
  let W := C.wires u hd
  let a := C.best u hd w
  have ht := maximizing_shift_global_placement_contraction d v W w (C.half_cross u hd)
    (fun _ ↦ terms) hd₀ heven hv hv'
  dsimp only at ht
  rw [decomposition_total] at ht
  refine ht.trans ?_
  have hpos : 0 < d := by omega
  have hr := placement_rounding_error_le d (W a) hpos
  have hc : (Fintype.card (PairKey (Group g V) d) : ℝ) ≤
      (Fintype.card (Word p × E) : ℝ) := by
    exact_mod_cast (component_card_bounds d (W a) hpos).2.2
  have hb := bundleScale_nonneg d
  have he := mul_le_mul_of_nonneg_right hc (show
    0 ≤ bundleScale d * (2 : ℝ)^60 + 2 * (mStar d : ℝ) by positivity)
  unfold perWire
  linarith only [hr,he]

theorem shrink (w : Width p E) (v : ℕ) (terms : PairKey (Group g V) d → Bool)
    (hd₀ : 4 ≤ d) (heven : 2 ∣ d) (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    let P := Fintype.card (Group p V)
    factor P d * C.chosen u hd w v terms ≤
      Price.rho * (factor P d * ∑ e, slotPower (w e)) +
      ((d:ℝ)^Price.beta * perWire d) * (P:ℝ)^Price.beta := by
  dsimp only
  apply normalized
  refine (C.contraction u hd w v terms hd₀ heven hv hv').trans ?_
  have hc : Fintype.card (Word p × E) ≤ Fintype.card (Group p V) * d := by
    rw [Fintype.card_prod, Fintype.card_prod, Nat.mul_assoc, ← S.size]
    exact Nat.mul_le_mul_left _ (by omega)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (perWire_nonneg _))

end SuperlinearMcsp.RegularNetwork.Shape.Paint
