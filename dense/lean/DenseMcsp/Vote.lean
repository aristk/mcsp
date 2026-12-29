/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Threshold

/-!
# An integer vote over small B₂ circuits for dense MCSP

The sampler below works for any exact integer vote, including a constant vote
and an empty family. The application uses the transfer at its original advantage.
`VoteResults` proves both bounds in the paper (§2, Integer votes) unconditionally.
-/

namespace DenseMcsp.Vote

open Finset Research.B2 DenseMcsp

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Sum of absolute integer coefficients. The threshold is free. -/
def massOf (a : ι → ℤ) : ℝ := ∑ j, |(a j : ℝ)|

def tally (a : ι → ℤ) (x : ι → Bool) : ℤ := ∑ j, if x j then a j else 0

def posBit (a : ℤ) (b : Bool) : Bool := Bool.xor b (decide (a < 0))

def score (a : ι → ℤ) (x : ι → Bool) : ℝ :=
  ∑ j, if posBit (a j) (x j) then |(a j : ℝ)| else 0

def cut (a : ι → ℤ) (t : ℤ) : ℝ :=
  (t : ℝ) + ∑ j, (if a j < 0 then -(a j : ℝ) else 0)

def clipped (a : ι → ℤ) (t : ℤ) : ℝ := min (massOf a + 1) (max 0 (cut a t))

lemma mass_nonneg (a : ι → ℤ) : 0 ≤ massOf a := sum_nonneg fun _ _ => abs_nonneg _

lemma shift (a : ι → ℤ) (t : ℤ) (x : ι → Bool) :
    score a x - cut a t = (tally a x : ℝ) - t := by
  have e : score a x = (tally a x : ℝ) + ∑ j, (if a j < 0 then -(a j : ℝ) else 0) := by
    unfold score tally
    rw [Int.cast_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : a j < 0
    · have h' : (a j : ℝ) < 0 := by exact_mod_cast h
      cases hx : x j <;> simp [posBit, h, abs_of_neg h']
    · have h' : (0 : ℝ) ≤ a j := by exact_mod_cast le_of_not_gt h
      cases hx : x j <;> simp [posBit, h, abs_of_nonneg h']
  rw [e, cut]
  ring

lemma score_range (a : ι → ℤ) (x : ι → Bool) : 0 ≤ score a x ∧ score a x ≤ massOf a := by
  unfold score massOf
  constructor
  · apply sum_nonneg
    intro j _
    split <;> simp
  · apply sum_le_sum
    intro j _
    split <;> simp

lemma yes_margin (a : ι → ℤ) (t : ℤ) (x : ι → Bool) (h : t ≤ tally a x) :
    clipped a t ≤ score a x := by
  have h' : (t : ℝ) ≤ tally a x := by exact_mod_cast h
  exact min_le_of_right_le (max_le (score_range a x).1 (by linarith [shift a t x]))

lemma no_margin (a : ι → ℤ) (t : ℤ) (x : ι → Bool) (h : ¬ t ≤ tally a x) :
    score a x + 1 ≤ clipped a t := by
  have hi : tally a x + 1 ≤ t := Int.lt_iff_add_one_le.mp (lt_of_not_ge h)
  have h' : (tally a x : ℝ) + 1 ≤ t := by exact_mod_cast hi
  exact le_min (add_le_add_left (score_range a x).2 _)
    (le_max_of_le_right (by linarith [shift a t x]))

def raw (a : ι → ℤ) (t : ℤ) : Bool ⊕ ι → ℝ
  | .inl false => clipped a t
  | .inl true => massOf a + 1 - clipped a t
  | .inr j => |(a j : ℝ)|

def prob (a : ι → ℤ) (t : ℤ) (i : Bool ⊕ ι) : ℝ := raw a t i / (2 * massOf a + 1)

lemma total_pos (a : ι → ℤ) : 0 < 2 * massOf a + 1 := by linarith [mass_nonneg a]

lemma prob_nonneg (a : ι → ℤ) (t : ℤ) (i : Bool ⊕ ι) : 0 ≤ prob a t i := by
  refine div_nonneg ?_ (total_pos a).le
  match i with
  | .inl false => exact le_min (by linarith [mass_nonneg a]) (le_max_left _ _)
  | .inl true => exact sub_nonneg.mpr (min_le_left _ _)
  | .inr j => exact abs_nonneg _

lemma prob_sum (a : ι → ℤ) (t : ℤ) : ∑ i, prob a t i = 1 := by
  unfold prob
  rw [← sum_div, Fintype.sum_sum_type, Fintype.sum_bool, div_eq_iff (total_pos a).ne']
  simp only [raw, massOf]
  ring

variable {N : ℕ}

/-- The extra gate covers the cost of complementing a negative coefficient. -/
def draw (a : ι → ℤ) (c : ι → Circuit N) : Bool ⊕ ι → Circuit N
  | .inl b => .output (.const b)
  | .inr j => (c j).xorOutput (.const (decide (a j < 0)))

omit [Fintype ι] in
lemma draw_cost (a : ι → ℤ) (c : ι → Circuit N) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ j, ((c j).cost : ℝ) + 1 ≤ B) (i : Bool ⊕ ι) :
    ((draw a c i).cost : ℝ) ≤ B := by
  cases i with
  | inl b => simpa [draw, Circuit.cost] using hB
  | inr j => simpa [draw, Circuit.cost_xorOutput] using hc j

lemma accept (a : ι → ℤ) (t : ℤ) (c : ι → Circuit N) (x : Fin N → Bool) :
    (∑ i, if (draw a c i).eval x then prob a t i else 0) =
      (massOf a + 1 - clipped a t + score a (fun j => (c j).eval x)) / (2 * massOf a + 1) := by
  have e : (∑ i, if (draw a c i).eval x then prob a t i else 0) =
      (∑ i, if (draw a c i).eval x then raw a t i else 0) / (2 * massOf a + 1) := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    split <;> simp [prob]
  rw [e, Fintype.sum_sum_type, Fintype.sum_bool]
  simp [draw, Circuit.eval_xorOutput, Circuit.eval, Wire.eval, raw, score, posBit]

lemma split_prob (a : ι → ℤ) (t : ℤ) (f : Bool ⊕ ι → Bool) :
    (∑ i, if f i then prob a t i else 0) + (∑ i, if f i then 0 else prob a t i) = 1 := by
  rw [← sum_add_distrib, ← prob_sum a t]
  apply sum_congr rfl
  intro i _
  split <;> simp

/-- An exact vote gives a sampler with a positive advantage on every input. -/
theorem sampler (a : ι → ℤ) (t : ℤ) (c : ι → Circuit N) (x : Fin N → Bool)
    {δ : ℝ} (hδ : δ * (2 * massOf a + 1) ≤ 1) :
    (t ≤ tally a (fun j => (c j).eval x) →
      1 / 2 + δ / 2 ≤ ∑ i, if (draw a c i).eval x then prob a t i else 0) ∧
    (¬ t ≤ tally a (fun j => (c j).eval x) →
      1 / 2 + δ / 2 ≤ ∑ i, if (draw a c i).eval x then 0 else prob a t i) := by
  constructor
  · intro h
    rw [accept, le_div_iff₀ (total_pos a)]
    linarith [yes_margin a t (fun j => (c j).eval x) h]
  · intro h
    have e := split_prob a t (fun i => (draw a c i).eval x)
    have h' : (∑ i, if (draw a c i).eval x then prob a t i else 0) ≤ 1 / 2 - δ / 2 := by
      rw [accept, div_le_iff₀ (total_pos a)]
      linarith [no_margin a t (fun j => (c j).eval x) h]
    linarith

/-- If the weight is small, one draw meets the success requirement of the transfer lemma. -/
lemma sampler_of_small {n u s : ℕ} (order : Fin (2 ^ n) ≃ Bits n)
    (a : ι → ℤ) (t : ℤ) (c : ι → Circuit (2 ^ n))
    (h : 2 * massOf a + 1 ≤ (2 : ℝ) ^ ((2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n)))
    (hex : ∀ x : Table n, MCSP x s ↔ t ≤ tally a (fun j => (c j).eval (fun k => x (order k)))) :
    (∀ x : Table n, MCSP x s → 1 / 2 + alpha n u / 2 ≤
      ∑ i, if (draw a c i).eval (fun k => x (order k)) then prob a t i else 0) ∧
    (∀ x : Table n, ¬ MCSP x s → 1 / 2 + alpha n u / 2 ≤
      ∑ i, if (draw a c i).eval (fun k => x (order k)) then 0 else prob a t i) := by
  have small : alpha n u * (2 * massOf a + 1) ≤ 1 := by
    rw [alpha, Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity), mul_one]
    exact h
  exact ⟨fun x hx => (sampler a t c _ small).1 ((hex x).mp hx),
    fun x hx => (sampler a t c _ small).2 (mt (hex x).mpr hx)⟩

/-- Conditional only on the two explicit analytic hypotheses of the local theorem. -/
theorem vote (tree : ExactTree) (law : CommonLaw) {n u : ℕ} {σ : ℝ}
    (hn : 2 ^ 128 ≤ n) (hu : 40 ≤ u) (huw : u ≤ wOf n) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hρ : 0 < rho n u σ) (order : Fin (2 ^ n) ≃ Bits n)
    (a : ι → ℤ) (t : ℤ) (c : ι → Circuit (2 ^ n))
    (hB : 0 ≤ (9 * σ - 6 - (27 * wOf n + 45) / n - 73 / 2 ^ u) * 2 ^ n)
    (hc : ∀ j, ((c j).cost : ℝ) + 1 ≤
      (9 * σ - 6 - (27 * wOf n + 45) / n - 73 / 2 ^ u) * 2 ^ n)
    (hex : ∀ x : Table n, MCSP x (sOf n σ) ↔
      t ≤ tally a (fun j => (c j).eval (fun k => x (order k)))) :
    (2 : ℝ) ^ ((2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * u + 16) * n)) < 2 * massOf a + 1 := by
  by_contra! h
  obtain ⟨yes, no⟩ := sampler_of_small order a t c h hex
  obtain ⟨i, _, _, hi⟩ := variable_threshold tree law hn hu huw hσ0 hσ1 hρ order
    univ (prob a t) (fun j _ => prob_nonneg a t j) (prob_sum a t) (draw a c) yes no
  exact hi.not_ge (draw_cost a c hB hc i)

/-- The extra gate fits into the slack of the coefficient at the dense threshold. -/
lemma slack {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    0 < rho n (wOf n) 1 ∧
    0 ≤ (3 - 28 * (wOf n : ℝ) / n) * 2 ^ n ∧
    (3 - 28 * (wOf n : ℝ) / n) * 2 ^ n + 1 ≤
      (9 * (1 : ℝ) - 6 - (27 * (wOf n : ℝ) + 45) / n - 73 / 2 ^ wOf n) * 2 ^ n := by
  obtain ⟨hw, hnw, _, hlarge⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n : ℝ) ≤ 2 ^ wOf n := by exact_mod_cast hnw
  have hw' : (128 : ℝ) ≤ wOf n := by exact_mod_cast hw
  have hd : (n : ℝ) < 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  have hl : 28 * (wOf n : ℝ) < n := by
    exact_mod_cast (show 28 * wOf n < n by omega)
  have he' : (1 : ℝ) / 2 ^ wOf n ≤ 1 / n := one_div_le_one_div_of_le hn0 he
  refine ⟨?_, ?_, ?_⟩
  · have hsmall : (3 * (wOf n : ℝ) + 13) / n < 1 := (div_lt_one hn0).mpr (by linarith)
    rw [rho, theta]
    have hid : (3 * (wOf n : ℝ) + 13) / n = (3 * wOf n + 5) / n + 8 * (1 / n) := by
      ring
    linarith
  · apply mul_nonneg _ (by positivity)
    linarith [(div_lt_one hn0).mpr hl]
  · have h1 : (1 : ℝ) ≤ 1 / n * 2 ^ n := by
      rw [one_div_mul_eq_div, le_div_iff₀ hn0, one_mul]
      exact hd.le
    have e : (27 * (wOf n : ℝ) + 45) / n + 73 / n + 1 / n ≤ 28 * wOf n / n := by
      rw [← add_div, ← add_div, div_le_div_iff_of_pos_right hn0]
      linarith
    have h73 : (73 : ℝ) / 2 ^ wOf n ≤ 73 / n :=
      div_le_div_of_nonneg_left (by norm_num) hn0 he
    calc
      _ ≤ (3 - 28 * (wOf n : ℝ) / n + 1 / n) * 2 ^ n := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma scaled_exponent {n : ℕ} (hn : 2 ^ 128 ≤ n) :
    (2 : ℝ) ^ n / (2 ^ 40 * (n : ℝ) ^ 24) + 2 ≤
      (2 : ℝ) ^ n / ((2 : ℝ) ^ (23 * wOf n + 16) * n) := by
  obtain ⟨hw, hnw, hwn, hlarge⟩ := w_facts hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hden : 2 * (2 ^ (23 * wOf n + 16) * n) ≤ 2 ^ 40 * n ^ 24 := by
    calc
      _ = 2 ^ 17 * (2 ^ wOf n) ^ 23 * n := by ring
      _ ≤ 2 ^ 17 * (2 * n) ^ 23 * n := by gcongr
      _ = 2 ^ 40 * n ^ 24 := by ring
  have hnum : 2 * (2 ^ 40 * n ^ 24) ≤ 2 ^ n := by
    calc
      _ ≤ 2 * (2 ^ 40 * (2 ^ wOf n) ^ 24) := by gcongr
      _ = 2 ^ (41 + 24 * wOf n) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hz : (2 : ℝ) ≤ (2 : ℝ) ^ n / (2 ^ 40 * (n : ℝ) ^ 24) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hnum
  have hc : (2 : ℝ) * (2 ^ (23 * wOf n + 16) * (n : ℝ)) ≤ 2 ^ 40 * (n : ℝ) ^ 24 := by
    exact_mod_cast hden
  calc
    _ ≤ 2 * ((2 : ℝ) ^ n / (2 ^ 40 * (n : ℝ) ^ 24)) := by linarith
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ (2 : ℝ) ^ n by positivity)]

/-- Reserving two bits in the exponent absorbs the two constant outputs of the sampler. -/
lemma mass_of_exponent {X Z S : ℝ} (hz : 0 ≤ Z) (hZX : Z + 2 ≤ X)
    (hm : (2 : ℝ) ^ X < 2 * S + 1) : (2 : ℝ) ^ Z < S := by
  have ht := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hZX
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ Z := Real.one_le_rpow (by norm_num) hz
  rw [Real.rpow_add (by norm_num), Real.rpow_two] at ht
  linarith

/-- Explicit mass bound for the threshold ⌊2ⁿ/n⌋. -/
theorem vote_three (tree : ExactTree) (law : CommonLaw) {n : ℕ}
    (hn : 2 ^ 128 ≤ n) (order : Fin (2 ^ n) ≃ Bits n)
    (a : ι → ℤ) (t : ℤ) (c : ι → Circuit (2 ^ n))
    (hc : ∀ j, ((c j).cost : ℝ) ≤ (3 - 28 * (wOf n : ℝ) / n) * 2 ^ n)
    (hex : ∀ x : Table n, MCSP x (2 ^ n / n) ↔
      t ≤ tally a (fun j => (c j).eval (fun k => x (order k)))) :
    (2 : ℝ) ^ ((2 : ℝ) ^ n / (2 ^ 40 * (n : ℝ) ^ 24)) < massOf a := by
  obtain ⟨hρ, hpos, hb⟩ := slack hn
  have hw : 40 ≤ wOf n := le_trans (by norm_num) (w_facts hn).1
  have hs : sOf n 1 = 2 ^ n / n := by
    simpa [sOf] using (Nat.floor_div_eq_div (K := ℝ) (2 ^ n) n)
  have he := vote tree law hn hw le_rfl one_pos le_rfl hρ order a t c
    ((add_nonneg hpos one_pos.le).trans hb) (fun j => (add_le_add_left (hc j) 1).trans hb)
    (by simpa only [hs] using hex)
  exact mass_of_exponent (by positivity) (scaled_exponent hn) he

end

end DenseMcsp.Vote
