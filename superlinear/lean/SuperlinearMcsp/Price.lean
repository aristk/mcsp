/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Explicit contraction for one two-wire gadget

Section 11.1 uses continuity at the endpoints. Here two tangent estimates give
a rational exponent and contraction factor. They apply to the rounded integer
block count. Only the hypotheses defining the four new widths enter the proof.
-/

noncomputable section

namespace SuperlinearMcsp.Price

/-- The power is 1 + delta. All constants are independent of any routing test. -/
def delta : ℝ := 1 / 2 ^ 34

def beta : ℝ := 1 + delta

def xi : ℝ := 1 - delta / 32

def rho : ℝ := (1 + xi) / 2

theorem parameters :
    1 < beta ∧ beta < 2 ∧ 1 / 2 ≤ xi ∧ xi < 1 ∧ rho = 1 - 1 / 2 ^ 40 := by
  norm_num [beta, delta, xi, rho]

/-- Average power cost of the two placements, omitting the common slot factor.
The four coefficients equal the reciprocals of the slot fractions raised to u. -/
def cost (u x y z r : ℝ) : ℝ :=
  ((4 / 3 : ℝ) ^ u * (x ^ (1 + u) + y ^ (1 + u)) +
    (2 : ℝ) ^ u * z ^ (1 + u) + (1 / 2 : ℝ) ^ u * r ^ (1 + u)) / 2

private theorem upper {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    x ^ u ≤ 1 + u * (x - 1) := by
  have h := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hu hu'
  rwa [show 1 + (x - 1) = x by ring] at h

private theorem lower {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x - u * (1 - x) ≤ x ^ (1 + u) := by
  have h := one_add_mul_self_le_rpow_one_add (s := x - 1)
    (by linarith) (show 1 ≤ 1 + u by linarith)
  rw [show 1 + (x - 1) = x by ring] at h
  linarith

private theorem small_lower {x u : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) :
    x - u * (63 * x + 1 / 64) ≤ x ^ (1 + u) := by
  have h := lower (show 0 ≤ 64 * x by positivity) hu
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) hx, Real.rpow_add (by norm_num :
    (0 : ℝ) < 64), Real.rpow_one] at h
  have h₁ := mul_le_mul_of_nonneg_right (upper (by norm_num : (0 : ℝ) ≤ 64) hu hu')
    (Real.rpow_nonneg hx (1 + u))
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_le_one hx hx' (by linarith : 1 ≤ 1 + u)) hu
  linarith [mul_nonneg hu hx]

private theorem endpoint {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) (hm : a ≤ 1 / 4096) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 - u / 32 ≤ a ^ (1 + u) + b ^ (1 + u) := by
  have h := small_lower ha (by linarith) hu hu'
  have ht := mul_le_mul_of_nonneg_left hm hu
  linarith [lower hb hu, congrArg (u * ·) hs]

private theorem upper_scaled {x u c : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hc : 0 ≤ c) :
    c ^ u * x ^ (1 + u) ≤ (1 + u * (c - 1)) * x := by
  exact mul_le_mul (upper hc hu hu') (Real.rpow_le_self_of_le_one hx hx' (by linarith))
    (Real.rpow_nonneg hx _) ((Real.rpow_nonneg hc _).trans (upper hc hu hu'))

/-- Common budget inequalities for both rows after dividing by total width. -/
structure Row (t x y z r : ℝ) : Prop where
  ht : 0 ≤ t
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  hr : 0 ≤ r
  stay : x + y + z ≤ 1
  move : r ≤ 1
  saved : x + y + z + r ≤ 2 - t
  cross : z ≤ 24 * t

theorem row_upper {u t x y z r : ℝ} (h : Row t x y z r) (hu : 0 ≤ u)
    (hu' : u ≤ 1 / 64) :
    cost u x y z r ≤ 1 - u / 12 - t / 4 := by
  obtain ⟨ht, hx, hy, hz, hr, hstay, hmove, hsave, hcross⟩ := h
  have hu1 : u ≤ 1 := by linarith
  have hu2 : 0 ≤ 1 - u / 2 := by linarith
  have uns := mul_le_mul_of_nonneg_left hsave hu2
  have sta := mul_le_mul_of_nonneg_left hstay hu
  have cro := mul_le_mul_of_nonneg_left hcross hu
  have err := mul_le_mul_of_nonneg_right hu' ht
  have ux := upper_scaled hx (by linarith) hu hu1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have uy := upper_scaled hy (by linarith) hu hu1 (by norm_num : (0 : ℝ) ≤ 4 / 3)
  have uz := upper_scaled hz (by linarith) hu hu1 (by norm_num : (0 : ℝ) ≤ 2)
  have ur := upper_scaled hr hmove hu hu1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  unfold cost
  linarith only [ux, uy, uz, ur, uns, sta, cro, err, ht]

private theorem deltap : 0 < delta := by norm_num [delta]

private theorem deltas : delta ≤ 1 / 64 := by norm_num [delta]

private theorem xi0 : 0 ≤ xi := le_trans (by norm_num) parameters.2.2.1

theorem normalized {a b t x y z r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) (h : Row t x y z r)
    (hblock : min a b ≤ 1 / 4096 ∨ 4 * delta ≤ t) :
    cost delta x y z r ≤ xi * (a ^ beta + b ^ beta) := by
  have du := deltap.le
  have du' : delta ≤ 1 := deltas.trans (by norm_num)
  refine (row_upper h du deltas).trans ?_
  unfold beta
  rcases hblock with small | enough
  · have bound : 1 - delta / 32 ≤ a ^ (1 + delta) + b ^ (1 + delta) := by
      rcases min_le_iff.mp small with left | right
      · exact endpoint ha hb hs left du du'
      · rw [add_comm]
        exact endpoint hb ha (by linarith) right du du'
    apply le_trans _ (mul_le_mul_of_nonneg_left bound xi0)
    unfold xi
    linarith [sq_nonneg delta, h.ht]
  · have bound : 1 - delta ≤ a ^ (1 + delta) + b ^ (1 + delta) := by
      linarith [lower ha du, lower hb du, congrArg (delta * ·) hs]
    apply le_trans _ (mul_le_mul_of_nonneg_left bound xi0)
    unfold xi
    linarith [sq_nonneg delta]

/-- Row constraints prior to dividing by the original width. -/
structure Widths (a b t x y z r : ℝ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  ht : 0 ≤ t
  hx : 0 ≤ x
  hy : 0 ≤ y
  hz : 0 ≤ z
  hr : 0 ≤ r
  stay : x + y + z ≤ a + b
  move : r ≤ a + b
  saved : x + y + z + r ≤ 2 * (a + b) - t
  cross : z ≤ 24 * t

theorem scale_row {a b t x y z r : ℝ} (h : Widths a b t x y z r) (hs : 0 < a + b) :
    Row (t / (a + b)) (x / (a + b)) (y / (a + b)) (z / (a + b)) (r / (a + b)) := by
  refine ⟨div_nonneg h.ht hs.le, div_nonneg h.hx hs.le, div_nonneg h.hy hs.le,
    div_nonneg h.hz hs.le, div_nonneg h.hr hs.le, ?_, ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div, div_le_iff₀ hs, one_mul]
    exact h.stay
  · rw [div_le_iff₀ hs, one_mul]
    exact h.move
  · rw [← add_div, ← add_div, ← add_div, div_le_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']
    exact h.saved
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.cross hs.le

private theorem scale_cost {s x y z r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hr : 0 ≤ r) (hs : 0 < s) :
    cost delta (x / s) (y / s) (z / s) (r / s) = cost delta x y z r / s ^ beta := by
  unfold cost beta
  rw [Real.div_rpow hx hs.le, Real.div_rpow hy hs.le, Real.div_rpow hz hs.le,
    Real.div_rpow hr hs.le]
  ring

/-- At scale at least 2^30 the loss of a block to integer rounding is harmless
away from the endpoints. Here 131072 = 2^17 is a loose upper bound for v. -/
theorem floor_margin {a b t : ℝ} (hlarge : (2 : ℝ) ^ 30 ≤ a + b)
    (ht : min a b ≤ 131072 * (t + 1)) :
    min (a / (a + b)) (b / (a + b)) ≤ 1 / 4096 ∨ 4 * delta ≤ t / (a + b) := by
  have hs : 0 < a + b := lt_of_lt_of_le (by norm_num) hlarge
  by_cases small : min a b ≤ (a + b) / 4096
  · left
    rcases min_le_iff.mp small with ha | hb
    · exact min_le_of_left_le ((div_le_iff₀ hs).mpr (by linarith))
    · exact min_le_of_right_le ((div_le_iff₀ hs).mpr (by linarith))
  · right
    rw [le_div_iff₀ hs]
    unfold delta
    linarith

theorem contraction_large {a b t x y z r : ℝ} (h : Widths a b t x y z r)
    (ht : min a b ≤ 131072 * (t + 1)) (hlarge : (2 : ℝ) ^ 30 ≤ a + b) :
    cost delta x y z r ≤ xi * (a ^ beta + b ^ beta) := by
  have hs : 0 < a + b := lt_of_lt_of_le (by norm_num) hlarge
  have hnorm := normalized (div_nonneg h.ha hs.le) (div_nonneg h.hb hs.le)
    (by rw [← add_div, div_self hs.ne']) (scale_row h hs) (floor_margin hlarge ht)
  rw [scale_cost h.hx h.hy h.hz h.hr hs, Real.div_rpow h.ha hs.le,
    Real.div_rpow h.hb hs.le, ← add_div, ← mul_div_assoc] at hnorm
  exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hs beta)).mp hnorm

private theorem contraction_small {a b t x y z r : ℝ} (h : Widths a b t x y z r)
    (hsmall : a + b ≤ (2 : ℝ) ^ 30) :
    cost delta x y z r ≤ (2 : ℝ) ^ 60 := by
  let s : ℝ := 2 ^ 30
  have hs : 1 ≤ s := by norm_num [s]
  have hs' : 0 < s := by linarith
  have hw : Widths s 0 t x y z r := by
    refine ⟨hs'.le, le_rfl, h.ht, h.hx, h.hy, h.hz, h.hr, ?_, ?_, ?_, h.cross⟩
    · simpa only [add_zero] using h.stay.trans hsmall
    · simpa only [add_zero] using h.move.trans hsmall
    · dsimp [s]
      linarith [h.saved]
  have hn := scale_row hw (by simpa only [add_zero] using hs')
  rw [add_zero] at hn
  have hu := row_upper hn deltap.le deltas
  rw [scale_cost h.hx h.hy h.hz h.hr hs'] at hu
  have hb : cost delta x y z r / s ^ beta ≤ 1 := by linarith [hn.ht, deltap]
  calc
    cost delta x y z r ≤ s ^ beta := (div_le_one (Real.rpow_pos_of_pos hs' _)).mp hb
    _ ≤ s ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs parameters.2.1.le
    _ = (2 : ℝ) ^ 60 := by rw [Real.rpow_two]; norm_num [s]

/-- A single common additive constant works for both placements at all sizes. -/
theorem contraction {a b t x y z r : ℝ} (h : Widths a b t x y z r)
    (ht : min a b ≤ 131072 * (t + 1)) :
    cost delta x y z r ≤ xi * (a ^ beta + b ^ beta) + (2 : ℝ) ^ 60 := by
  rcases le_total ((2 : ℝ) ^ 30) (a + b) with hlarge | hsmall
  · exact (contraction_large h ht hlarge).trans (le_add_of_nonneg_right (by positivity))
  · exact (contraction_small h hsmall).trans (le_add_of_nonneg_left
      (mul_nonneg xi0 (add_nonneg (Real.rpow_nonneg h.ha _) (Real.rpow_nonneg h.hb _))))

/-- The two rows of the identity have a common bound with the actual floor
`t = min a b / v`. The cost arguments and widths are real, so no truncation
of a nonintegral power or a slot fraction is implicit. -/
theorem two_rows (a b v : ℕ) (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    let t : ℝ := ↑(min a b / v)
    let bound := xi * ((a : ℝ) ^ beta + (b : ℝ) ^ beta) + (2 : ℝ) ^ 60
    cost delta (a - 24 * t) (b - t) (24 * t) (a + b) ≤ bound ∧
    cost delta a b 0 (a + b - t) ≤ bound := by
  let q := min a b / v
  have hv0 : 0 < v := by omega
  have h₁ : 24 * q ≤ min a b := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left q hv).trans (Nat.div_mul_le_self _ _)
  have h₂ : min a b ≤ 131072 * (q + 1) := by
    have hm : min a b < (q + 1) * v :=
      (Nat.div_lt_iff_lt_mul hv0).mp (Nat.lt_succ_self _)
    rw [mul_comm]
    exact hm.le.trans (Nat.mul_le_mul_left _ hv')
  have ht : min (a : ℝ) (b : ℝ) ≤ 131072 * ((q : ℝ) + 1) := by exact_mod_cast h₂
  have hta : 24 * (q : ℝ) ≤ (a : ℝ) := by exact_mod_cast (h₁.trans (min_le_left _ _))
  have htb : (q : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show q ≤ b by omega)
  constructor
  · apply contraction (t := q) _ ht
    constructor <;> first | positivity | linarith
  · apply contraction (t := q) _ ht
    constructor <;> first | positivity | linarith [Nat.cast_nonneg (α := ℝ) q]

end SuperlinearMcsp.Price
