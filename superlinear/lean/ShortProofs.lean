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
# Alternate proofs for Sections 11.1, 13.2 and 13.3

The pair-price definitions, row estimate and rescaling are adapted from
SuperlinearMcsp/Price.lean. A single tangent estimate applies on the whole
interval of normalized widths. The iteration uses an augmented energy.
The last two lemmas account for layouts and the total number of pair choices.
These arguments do not certify the full MCSP theorem.
-/

noncomputable section

namespace SuperlinearMcsp.ReviewPrice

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

theorem one_tangent {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (ht : 0 ≤ t) (hm : a ≤ 131072 * t + 1 / 4096) :
    1 - delta / 12 - t / 4 ≤ xi * (a ^ beta + b ^ beta) := by
  have ha' := small_lower ha (by linarith : a ≤ 1) deltap.le (deltas.trans (by norm_num))
  have hb' := lower hb deltap.le
  have den : 1 - delta / 32 - t / 4 ≤ a ^ beta + b ^ beta := by
    unfold beta
    unfold delta at *
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left den xi0)
  unfold xi delta
  linarith

theorem normalized {a b t x y z r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) (h : Row t x y z r)
    (hblock : min a b ≤ 131072*t + 1/4096) :
    cost delta x y z r ≤ xi * (a ^ beta + b ^ beta) := by
  refine (row_upper h deltap.le deltas).trans ?_
  rcases min_le_iff.mp hblock with h₁ | h₂
  · exact one_tangent ha hb hs h.ht h₁
  · rw [add_comm (a^beta)]
    exact one_tangent hb ha (by linarith) h.ht h₂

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

theorem floor_margin {a b t : ℝ} (hlarge : (2 : ℝ) ^ 30 ≤ a + b)
    (ht : min a b ≤ 131072 * (t + 1)) :
    min (a / (a + b)) (b / (a + b)) ≤ 131072*(t/(a+b)) + 1/4096 := by
  have hs : 0 < a + b := lt_of_lt_of_le (by norm_num) hlarge
  rcases min_le_iff.mp ht with ha | hb
  · apply min_le_of_left_le
    rw [div_le_iff₀ hs, add_mul, mul_assoc, div_mul_cancel₀ _ hs.ne']
    linarith
  · apply min_le_of_right_le
    rw [div_le_iff₀ hs, add_mul, mul_assoc, div_mul_cancel₀ _ hs.ne']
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

end SuperlinearMcsp.ReviewPrice
end

#print axioms SuperlinearMcsp.ReviewPrice.two_rows

noncomputable section
namespace SuperlinearMcsp.ReviewIteration
theorem energy_step {β c e e' p p' : ℝ} (hb : 1 ≤ β)
    (hc : 0 ≤ c) (hp : 0 ≤ p') (hk : 8*p' ≤ p)
    (he : e' ≤ e/4 + c*p^β) :
    e' + 8*c*(p')^β ≤ (e + 8*c*p^β)/4 := by
  have hh : 8*p'^β ≤ p^β := by
    calc
      _ ≤ (8:ℝ)^β*p'^β := mul_le_mul_of_nonneg_right
        (Real.self_le_rpow_of_one_le (by norm_num) hb) (Real.rpow_nonneg hp _)
      _ = (8*p')^β := (Real.mul_rpow (by norm_num) hp).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hk (by linarith)
  linarith only [he, mul_le_mul_of_nonneg_left hh hc]

theorem energy {β c : ℝ} (e p : ℕ → ℝ)
    (hb : 1 ≤ β) (hc : 0 ≤ c) (hp : ∀ i, 0 ≤ p i)
    (hk : ∀ i, 8*p (i+1) ≤ p i) (he : ∀ i, e (i+1) ≤ e i/4 + c*(p i)^β)
    (s : ℕ) :
    e s ≤ (1/4:ℝ)^s * (e 0 + 8*c*(p 0)^β) := by
  have hs : e s + 8*c*(p s)^β ≤ (1/4:ℝ)^s * (e 0 + 8*c*(p 0)^β) := by
    induction s with
    | zero => simp
    | succ i ih =>
      have h := energy_step hb hc (hp (i+1)) (hk i) (he i)
      rw [pow_succ]
      linarith only [ih,h]
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.rpow_nonneg (hp s) _))).trans hs

#print axioms SuperlinearMcsp.ReviewIteration.energy


theorem one_group {d : ℕ} (h : 4 ≤ d) :
    16*d^2 ≤ 8*d^3 ∧ d*d + 1 ≤ 8*d^3 := by
  have hh : 16*d^2 ≤ 8*d^3 := by
    calc
      _ = 8*d^2*2 := by ring
      _ ≤ 8*d^2*d := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact ⟨hh, (by nlinarith : d*d+1 ≤ 16*d^2).trans hh⟩

/-- A stage with a fixed set of templates adds no pair bits.
For a grouping stage, p i = p (i+1) * K and k i ≤ K-1.
Here k i is the number of pair bits at each new group. -/
theorem pair_bits (p k : ℕ → ℕ)
    (h : ∀ i, p (i+1) * (k i+1) ≤ p i) (s : ℕ) :
    (∑ i ∈ Finset.range s, p (i+1) * k i) + p s ≤ p 0 := by
  induction s with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, Nat.add_assoc, ← Nat.mul_succ]
    exact (Nat.add_le_add_left (h i) _).trans ih

#print axioms SuperlinearMcsp.ReviewIteration.one_group
#print axioms SuperlinearMcsp.ReviewIteration.pair_bits
end SuperlinearMcsp.ReviewIteration
end
