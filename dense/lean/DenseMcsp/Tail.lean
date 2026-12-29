/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Model

/-!
# The credit argument of Theorem 2 (end of §3 of `dense-mcsp.tex`)

A *credited tree* is an affine decision tree whose queries carry a number `d`. The two
answers of a query receive the credits `9 - d` (answer `0`) and `9 + d` (answer `1`).
`Budget B s t` says that along every path the credits of all questions except the last one
sum to at most `B`, starting from the already spent amount `s`.

`tail_bound` is inequality `eq:tail`: for a fair credited tree with `|d| ≤ 3` at every
node and budget `B = 6N + g`,
`U[depth > h] ≤ exp(-((9h - B)₊)² / (18h))`.

The proof is the exponential-moment argument of the paper. `halves` is the fact that a
query that varies on a cell splits it into two cells of equal size.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Shifts of the cube -/

/-- Addition of `δ` to a point of the cube. -/
def shift (δ X : ι → Bool) : ι → Bool := fun i => xor (δ i) (X i)

omit [Fintype ι] [DecidableEq ι] in
theorem shift_shift (δ X : ι → Bool) : shift δ (shift δ X) = X := by
  funext i
  unfold shift
  cases δ i <;> cases X i <;> rfl

omit [Fintype ι] [DecidableEq ι] in
theorem shift_shift_left (X Y : ι → Bool) : shift (shift X Y) X = Y := by
  funext i
  unfold shift
  cases X i <;> cases Y i <;> rfl

theorem val_xor (p q : Bool) : val (xor p q) = val p + val q := by
  cases p <;> cases q <;> decide

/-- The linear part of a form. -/
def Form.lin (a : Form ι) (δ : ι → Bool) : ZMod 2 := ∑ i, a.coeff i * val (δ i)

omit [DecidableEq ι] in
theorem Form.value_shift (a : Form ι) (δ X : ι → Bool) :
    a.value (shift δ X) = a.value X + a.lin δ := by
  unfold Form.value Form.lin shift
  simp only [val_xor, mul_add, sum_add_distrib]
  ring

theorem zmod2_eq_of_decide {u v : ZMod 2} (h : decide (u = 1) = decide (v = 1)) : u = v := by
  revert u v
  decide

theorem zmod2_eq_zero_of_ne {u : ZMod 2} (h : ¬ u = 1) : u = 0 := by
  revert u
  decide

theorem zmod2_bit_add_one (u : ZMod 2) : decide (u + 1 = 1) = !decide (u = 1) := by
  revert u
  decide

omit [DecidableEq ι] in
/-- Points of a common cell differ by a vector on which every equation has linear part `0`. -/
theorem inCell_shift {E : System ι} {X0 Y0 : ι → Bool} (h0 : InCell E X0) (h1 : InCell E Y0)
    {X : ι → Bool} (hX : InCell E X) : InCell E (shift (shift X0 Y0) X) := by
  intro p hp
  have e0 := h0 p hp
  have e1 := h1 p hp
  have hv : p.1.value X0 = p.1.value Y0 :=
    zmod2_eq_of_decide (show decide (p.1.value X0 = 1) = decide (p.1.value Y0 = 1) from
      e0.trans e1.symm)
  have hy := Form.value_shift p.1 (shift X0 Y0) X0
  rw [shift_shift_left] at hy
  have hl : p.1.lin (shift X0 Y0) = 0 := by linear_combination -hy - hv
  have hxp := hX p hp
  unfold Form.bit at hxp ⊢
  rw [Form.value_shift, hl, add_zero]
  exact hxp

omit [DecidableEq ι] in
/-- A query that varies on the cell flips its bit under the shift. -/
theorem bit_shift {a : Form ι} {X0 Y0 : ι → Bool} (h0 : a.bit X0 = false) (h1 : a.bit Y0 = true)
    (X : ι → Bool) : a.bit (shift (shift X0 Y0) X) = !a.bit X := by
  have hx : a.value X0 = 0 := by
    apply zmod2_eq_zero_of_ne
    intro h
    have : a.bit X0 = true := by unfold Form.bit; exact decide_eq_true h
    rw [this] at h0
    exact Bool.noConfusion h0
  have hy1 : a.value Y0 = 1 := by
    unfold Form.bit at h1
    exact of_decide_eq_true h1
  have hy := Form.value_shift a (shift X0 Y0) X0
  rw [shift_shift_left, hx, hy1] at hy
  have hl : a.lin (shift X0 Y0) = 1 := by linear_combination -hy
  unfold Form.bit
  rw [Form.value_shift, hl, zmod2_bit_add_one]

/-! ### Sums over a cell -/

/-- The sum of `f` over the cell of the system `E`. -/
noncomputable def cellSum (E : System ι) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ X, ind (InCell E X) * f X

theorem ind_iff {p q : Prop} (h : p ↔ q) : ind p = ind q := by
  rw [propext h]

theorem cellSum_nonneg (E : System ι) {f : (ι → Bool) → ℝ} (hf : ∀ X, 0 ≤ f X) :
    0 ≤ cellSum E f :=
  sum_nonneg fun X _ => mul_nonneg (ind_nonneg _) (hf X)

theorem cellSum_congr {E : System ι} {f g : (ι → Bool) → ℝ}
    (h : ∀ X, InCell E X → f X = g X) : cellSum E f = cellSum E g := by
  unfold cellSum
  refine sum_congr rfl fun X _ => ?_
  by_cases hX : InCell E X
  · rw [h X hX]
  · rw [ind_of_not hX, zero_mul, zero_mul]

theorem cellSum_const_mul (E : System ι) (c : ℝ) (f : (ι → Bool) → ℝ) :
    cellSum E (fun X => c * f X) = c * cellSum E f := by
  unfold cellSum
  rw [mul_sum]
  exact sum_congr rfl fun X _ => by ring

theorem cellSum_split (E : System ι) (a : Form ι) (f : (ι → Bool) → ℝ) :
    cellSum E f = cellSum ((a, false) :: E) f + cellSum ((a, true) :: E) f := by
  unfold cellSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  rw [← add_mul]
  congr 1
  have h : InCell E X ↔ (InCell ((a, false) :: E) X ∨ InCell ((a, true) :: E) X) := by
    simp only [inCell_cons]
    cases hb : a.bit X <;> simp
  have hd : ¬ (InCell ((a, false) :: E) X ∧ InCell ((a, true) :: E) X) := by
    rintro ⟨h0, h1⟩
    rw [inCell_cons] at h0 h1
    rw [h0.1] at h1
    exact Bool.false_ne_true h1.1
  rw [ind_iff h, ind_or hd]

/-- A query that varies on the cell splits it into two cells of equal size. -/
theorem halves {E : System ι} {a : Form ι}
    (hv : ∃ X Y, InCell E X ∧ InCell E Y ∧ a.bit X = false ∧ a.bit Y = true) :
    cellSum ((a, false) :: E) (fun _ => 1) = cellSum ((a, true) :: E) (fun _ => 1) := by
  obtain ⟨X0, Y0, h0, h1, b0, b1⟩ := hv
  let δ := shift X0 Y0
  let e : (ι → Bool) ≃ (ι → Bool) := ⟨shift δ, shift δ, shift_shift δ, shift_shift δ⟩
  have flip : ∀ X, a.bit (shift δ X) = !a.bit X := bit_shift b0 b1
  have cell : ∀ X, InCell E X → InCell E (shift δ X) := fun X hX => inCell_shift h0 h1 hX
  unfold cellSum
  refine Fintype.sum_equiv e _ _ fun X => ?_
  have h : InCell ((a, false) :: E) X ↔ InCell ((a, true) :: E) (e X) := by
    simp only [inCell_cons, e, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨hb, hc⟩
      exact ⟨by rw [flip, hb]; rfl, cell X hc⟩
    · rintro ⟨hb, hc⟩
      have hc' := cell _ hc
      rw [shift_shift] at hc'
      refine ⟨?_, hc'⟩
      rw [flip] at hb
      cases hx : a.bit X
      · rfl
      · rw [hx] at hb
        exact absurd hb (by decide)
  rw [ind_iff h]

/-! ### Credited trees -/

/-- An affine decision tree with a number `d` at each query. -/
inductive CTree (ι : Type*) where
  | leaf : Bool → CTree ι
  | query : Form ι → ℝ → CTree ι → CTree ι → CTree ι

namespace CTree

/-- The underlying tree. -/
def forget : CTree ι → Tree ι
  | leaf b => .leaf b
  | query a _ t₀ t₁ => .query a t₀.forget t₁.forget

/-- Every `d` lies in `[-3, 3]`. -/
def Bounded : CTree ι → Prop
  | leaf _ => True
  | query _ d t₀ t₁ => |d| ≤ 3 ∧ t₀.Bounded ∧ t₁.Bounded

/-- Along every path the credits of all questions except the last one, added to the
    amount `s` already spent, stay within `B`. -/
def Budget (B : ℝ) : ℝ → CTree ι → Prop
  | _, leaf _ => True
  | s, query _ d t₀ t₁ => s ≤ B ∧ Budget B (s + (9 - d)) t₀ ∧ Budget B (s + (9 + d)) t₁

/-- The sum of `9 - credit` over the first `r` questions on the path of `X`. -/
def walk : CTree ι → (ι → Bool) → ℕ → ℝ
  | leaf _, _, _ => 0
  | query _ _ _ _, _, 0 => 0
  | query a d t₀ t₁, X, r + 1 =>
      if a.bit X then -d + t₁.walk X r else d + t₀.walk X r

omit [DecidableEq ι] in
theorem depth_query (a : Form ι) (d : ℝ) (t₀ t₁ : CTree ι) (X : ι → Bool) :
    (query a d t₀ t₁).forget.depth X =
      (if a.bit X then t₁.forget.depth X else t₀.forget.depth X) + 1 := rfl

omit [DecidableEq ι] in
/-- The credits spent before reaching depth `r + 1` are bounded by the budget. -/
theorem budget_walk {B : ℝ} : ∀ (t : CTree ι) (s : ℝ) (X : ι → Bool) (r : ℕ),
    Budget B s t → r < t.forget.depth X → s + 9 * r - t.walk X r ≤ B := by
  intro t
  induction t with
  | leaf b => intro s X r _ h; exact absurd h (by simp [forget, Tree.depth])
  | query a d t₀ t₁ ih₀ ih₁ =>
    intro s X r hb hr
    obtain ⟨hs, hb₀, hb₁⟩ := hb
    cases r with
    | zero => simp [walk, hs]
    | succ r =>
      rw [depth_query] at hr
      cases hbit : a.bit X
      · rw [hbit] at hr
        simp only [Bool.false_eq_true, ite_false] at hr
        have := ih₀ (s + (9 - d)) X r hb₀ (by omega)
        simp only [walk, hbit, Bool.false_eq_true, ite_false]
        push_cast
        linarith
      · rw [hbit] at hr
        simp only [ite_true] at hr
        have := ih₁ (s + (9 + d)) X r hb₁ (by omega)
        simp only [walk, hbit, ite_true]
        push_cast
        linarith

/-- Exponential moment of the walk over a cell. -/
theorem mgf (l : ℝ) : ∀ (t : CTree ι) (E : System ι) (r : ℕ),
    t.Bounded → Tree.Fair E t.forget →
    cellSum E (fun X => Real.exp (l * t.walk X r)) ≤
      cellSum E (fun _ => 1) * Real.exp (9 * l ^ 2 * r / 2) := by
  intro t
  induction t with
  | leaf b =>
    intro E r _ _
    have h1 : (1 : ℝ) ≤ Real.exp (9 * l ^ 2 * r / 2) := Real.one_le_exp (by positivity)
    have hc : 0 ≤ cellSum E (fun _ => (1 : ℝ)) := cellSum_nonneg E fun _ => zero_le_one
    simp only [walk, mul_zero, Real.exp_zero]
    nlinarith
  | query a d t₀ t₁ ih₀ ih₁ =>
    intro E r hb hf
    obtain ⟨hd, hb₀, hb₁⟩ := hb
    obtain ⟨hw, hf₀, hf₁⟩ := hf
    cases r with
    | zero => simp [walk]
    | succ r =>
      have hs := cellSum_split E a (fun X => Real.exp (l * (query a d t₀ t₁).walk X (r + 1)))
      have e₀ : cellSum ((a, false) :: E)
            (fun X => Real.exp (l * (query a d t₀ t₁).walk X (r + 1))) =
          Real.exp (l * d) * cellSum ((a, false) :: E) (fun X => Real.exp (l * t₀.walk X r)) := by
        rw [← cellSum_const_mul]
        apply cellSum_congr
        intro X hX
        have hbit : a.bit X = false := ((inCell_cons _ _ _ _).1 hX).1
        simp only [walk, hbit, Bool.false_eq_true, ite_false, mul_add, Real.exp_add]
      have e₁ : cellSum ((a, true) :: E)
            (fun X => Real.exp (l * (query a d t₀ t₁).walk X (r + 1))) =
          Real.exp (-(l * d)) * cellSum ((a, true) :: E) (fun X => Real.exp (l * t₁.walk X r)) := by
        rw [← cellSum_const_mul]
        apply cellSum_congr
        intro X hX
        have hbit : a.bit X = true := ((inCell_cons _ _ _ _).1 hX).1
        simp only [walk, hbit, ite_true, mul_add, Real.exp_add, mul_neg]
      have i₀ := ih₀ ((a, false) :: E) r hb₀ hf₀
      have i₁ := ih₁ ((a, true) :: E) r hb₁ hf₁
      have hh := halves hw
      have hsplit := cellSum_split E a (fun _ => (1 : ℝ))
      set m := cellSum ((a, false) :: E) (fun _ => (1 : ℝ)) with hm
      have hm0 : 0 ≤ m := cellSum_nonneg _ fun _ => zero_le_one
      set Ee := Real.exp (9 * l ^ 2 * r / 2) with hEe
      have hEe0 : 0 < Ee := Real.exp_pos _
      have hcosh : Real.exp (l * d) + Real.exp (-(l * d)) ≤ 2 * Real.exp (9 * l ^ 2 / 2) := by
        have h1 := Real.cosh_le_exp_half_sq (l * d)
        rw [Real.cosh_eq] at h1
        have h2 : (l * d) ^ 2 / 2 ≤ 9 * l ^ 2 / 2 := by
          have : d ^ 2 ≤ 9 := by nlinarith [abs_le.1 hd, sq_abs d]
          nlinarith [sq_nonneg l]
        have h3 := Real.exp_le_exp.2 h2
        linarith
      have hexp : Real.exp (9 * l ^ 2 * ((r + 1 : ℕ) : ℝ) / 2) = Ee * Real.exp (9 * l ^ 2 / 2) := by
        rw [hEe, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [hs, e₀, e₁, hexp, hsplit, ← hh]
      have a0 : Real.exp (l * d) * cellSum ((a, false) :: E) (fun X => Real.exp (l * t₀.walk X r))
          ≤ Real.exp (l * d) * (m * Ee) :=
        mul_le_mul_of_nonneg_left i₀ (Real.exp_pos _).le
      have a1 : Real.exp (-(l * d)) *
            cellSum ((a, true) :: E) (fun X => Real.exp (l * t₁.walk X r))
          ≤ Real.exp (-(l * d)) * (m * Ee) := by
        have : cellSum ((a, true) :: E) (fun X => Real.exp (l * t₁.walk X r)) ≤ m * Ee := by
          have := i₁
          rw [← hh] at this
          exact this
        exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      have key : m * Ee * (Real.exp (l * d) + Real.exp (-(l * d))) ≤
          m * Ee * (2 * Real.exp (9 * l ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hcosh (mul_nonneg hm0 hEe0.le)
      nlinarith [key, a0, a1]

end CTree

/-! ### The tail bound -/

/-- Inequality `eq:tail` for a credited tree. -/
theorem tail_bound (t : CTree ι) (B : ℝ) (hbd : t.Bounded) (hbud : t.Budget B 0)
    (hf : Tree.Fair [] t.forget) (h : ℕ) (hh : 0 < h) :
    U (fun X => h < t.forget.depth X) ≤
      Real.exp (-((max (9 * (h : ℝ) - B) 0) ^ 2 / (18 * h))) := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hone : cellSum ([] : System ι) (fun _ => (1 : ℝ)) = Fintype.card (ι → Bool) := by
    unfold cellSum
    simp [inCell_nil, ind_of]
  rcases le_or_gt (9 * (h : ℝ) - B) 0 with hT | hT
  · rw [max_eq_right hT]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero]
    exact U_le_one _
  · rw [max_eq_left hT.le]
    set T := 9 * (h : ℝ) - B with hTdef
    set l := T / (9 * h) with hl
    have hl0 : 0 < l := by positivity
    have pt : ∀ X, ind (h < t.forget.depth X) ≤
        Real.exp (-(l * T)) * Real.exp (l * t.walk X h) := by
      intro X
      rw [← Real.exp_add]
      by_cases hX : h < t.forget.depth X
      · rw [ind_of hX]
        have := CTree.budget_walk t 0 X h hbud hX
        have hw : T ≤ t.walk X h := by rw [hTdef]; linarith
        apply Real.one_le_exp
        nlinarith
      · rw [ind_of_not hX]
        exact (Real.exp_pos _).le
    have hsum : ∑ X, ind (h < t.forget.depth X) ≤
        Real.exp (-(l * T)) * (Fintype.card (ι → Bool) * Real.exp (9 * l ^ 2 * h / 2)) := by
      have m := CTree.mgf l t [] h hbd hf
      rw [hone] at m
      have : cellSum ([] : System ι) (fun X => Real.exp (l * t.walk X h)) =
          ∑ X, Real.exp (l * t.walk X h) := by
        unfold cellSum
        simp [inCell_nil, ind_of]
      rw [this] at m
      calc ∑ X, ind (h < t.forget.depth X)
          ≤ ∑ X, Real.exp (-(l * T)) * Real.exp (l * t.walk X h) := sum_le_sum fun X _ => pt X
        _ = Real.exp (-(l * T)) * ∑ X, Real.exp (l * t.walk X h) := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left m (Real.exp_pos _).le
    unfold U
    rw [div_le_iff₀ card_pos]
    refine hsum.trans (le_of_eq ?_)
    have hexp : Real.exp (-(l * T)) * Real.exp (9 * l ^ 2 * h / 2) =
        Real.exp (-(T ^ 2 / (18 * h))) := by
      rw [← Real.exp_add]
      congr 1
      rw [hl]
      field_simp
      ring
    rw [← hexp]
    ring

end DenseMcsp
