/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Research.Foundations.B2

/-!
# Affine cells, affine decision trees and uniform mass

Definitions for the formalization of `dense-mcsp.tex` ("Affine Decision Trees, Pseudorandomness
and Randomized Circuit Lower Bounds for MCSP"). Circuits, truth tables and `MCSP` are those of `Research.B2`
(Kavanagh, release v1.0.0).

* `Form ι` is an affine form `X ↦ c + ∑ᵢ aᵢ Xᵢ` over `𝔽₂` on the cube `ι → Bool`.
* A `System ι` is a list of equations `form = bit`; `InCell E` is its solution set.
  A system of `k` equations cuts out a cell of codimension at most `k` (or the empty set),
  and a cell of codimension `q` is cut out by `q` equations, so "every system with at most
  `h` equations" is the paper's "every affine cell of codimension at most `h`".
* `Tree ι` is an affine decision tree. `Tree.Fair` is the paper's requirement that each
  query varies on the cell given by the earlier answers.
* `U P` is the uniform probability of `P`; `mass ν P` is the mass of `P` under weights `ν`.
-/

namespace DenseMcsp

open Finset

/-- Address bits of an `n`-input truth table, as in Kavanagh's `LookupBank.Bits`. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- A bit as an element of `𝔽₂`. -/
def val (b : Bool) : ZMod 2 := if b then 1 else 0

/-- An affine form `X ↦ c + ∑ᵢ aᵢ Xᵢ` over `𝔽₂`. -/
structure Form (ι : Type*) where
  coeff : ι → ZMod 2
  const : ZMod 2

/-- A list of affine equations `form = bit`. -/
abbrev System (ι : Type*) := List (Form ι × Bool)

/-- Affine decision trees. `query a t₀ t₁` continues with `t₁` when the bit of `a` is one. -/
inductive Tree (ι : Type*) where
  | leaf : Bool → Tree ι
  | query : Form ι → Tree ι → Tree ι → Tree ι

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The value of an affine form in `𝔽₂`. -/
def Form.value (a : Form ι) (X : ι → Bool) : ZMod 2 :=
  a.const + ∑ i, a.coeff i * val (X i)

/-- The bit returned by an affine query. -/
def Form.bit (a : Form ι) (X : ι → Bool) : Bool := decide (a.value X = 1)

/-- The solution set of a system of affine equations. -/
def InCell (E : System ι) (X : ι → Bool) : Prop := ∀ p ∈ E, p.1.bit X = p.2

namespace Tree

/-- The answer of the tree on an input. -/
def eval : Tree ι → (ι → Bool) → Bool
  | leaf b, _ => b
  | query a t₀ t₁, X => if a.bit X then t₁.eval X else t₀.eval X

/-- The number of queries asked on an input. -/
def depth : Tree ι → (ι → Bool) → ℕ
  | leaf _, _ => 0
  | query a t₀ t₁, X => (if a.bit X then t₁.depth X else t₀.depth X) + 1

/-- Every query takes both values on the cell given by the earlier answers `E`. -/
def Fair : System ι → Tree ι → Prop
  | _, leaf _ => True
  | E, query a t₀ t₁ =>
      (∃ X Y, InCell E X ∧ InCell E Y ∧ a.bit X = false ∧ a.bit Y = true) ∧
        Fair ((a, false) :: E) t₀ ∧ Fair ((a, true) :: E) t₁

end Tree

theorem inCell_nil (X : ι → Bool) : InCell ([] : System ι) X := by
  simp [InCell]

theorem inCell_cons (a : Form ι) (b : Bool) (E : System ι) (X : ι → Bool) :
    InCell ((a, b) :: E) X ↔ a.bit X = b ∧ InCell E X := by
  simp [InCell]

/-! ### Change of coordinates for forms and trees -/

/-- An affine form on `κ` read through `e : κ ≃ ι`, as a form on `ι`. -/
def Form.transport (e : κ ≃ ι) (a : Form κ) : Form ι :=
  ⟨fun i => a.coeff (e.symm i), a.const⟩

theorem Form.bit_transport (e : κ ≃ ι) (a : Form κ) (x : ι → Bool) :
    (a.transport e).bit x = a.bit (fun j => x (e j)) := by
  have hv : (a.transport e).value x = a.value (fun j => x (e j)) := by
    unfold Form.value Form.transport
    congr 1
    rw [show (∑ i, a.coeff (e.symm i) * val (x i)) =
        ∑ j, a.coeff (e.symm (e j)) * val (x (e j)) from
      (Equiv.sum_comp e (fun i => a.coeff (e.symm i) * val (x i))).symm]
    simp
  simp only [Form.bit, hv]

/-- A tree on `κ` read through `e : κ ≃ ι`, as a tree on `ι`. -/
def Tree.transport (e : κ ≃ ι) : Tree κ → Tree ι
  | .leaf b => .leaf b
  | .query a t₀ t₁ => .query (a.transport e) (t₀.transport e) (t₁.transport e)

theorem Tree.eval_transport (e : κ ≃ ι) (t : Tree κ) (x : ι → Bool) :
    (t.transport e).eval x = t.eval (fun j => x (e j)) := by
  induction t with
  | leaf b => rfl
  | query a t₀ t₁ ih₀ ih₁ =>
    simp only [Tree.transport, Tree.eval, Form.bit_transport, ih₀, ih₁]

theorem Tree.depth_transport (e : κ ≃ ι) (t : Tree κ) (x : ι → Bool) :
    (t.transport e).depth x = t.depth (fun j => x (e j)) := by
  induction t with
  | leaf b => rfl
  | query a t₀ t₁ ih₀ ih₁ =>
    simp only [Tree.transport, Tree.depth, Form.bit_transport, ih₀, ih₁]

/-! ### Indicators -/

open Classical in
/-- `1` if the proposition holds and `0` otherwise. -/
noncomputable def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_of {p : Prop} (h : p) : ind p = 1 := by
  unfold ind; exact ite_eq_left h

theorem ind_of_not {p : Prop} (h : ¬ p) : ind p = 0 := by
  unfold ind; exact ite_eq_right h

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by
  by_cases hp : p
  · rw [ind_of hp]; norm_num
  · rw [ind_of_not hp]

theorem ind_le_one (p : Prop) : ind p ≤ 1 := by
  by_cases hp : p
  · rw [ind_of hp]
  · rw [ind_of_not hp]; norm_num

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_of hp, ind_of (h hp)]
  · rw [ind_of_not hp]; exact ind_nonneg q

theorem ind_or {p q : Prop} (h : ¬ (p ∧ q)) : ind (p ∨ q) = ind p + ind q := by
  by_cases hp : p
  · have hq : ¬ q := fun hq => h ⟨hp, hq⟩
    rw [ind_of (Or.inl hp), ind_of hp, ind_of_not hq]; norm_num
  · by_cases hq : q
    · rw [ind_of (Or.inr hq), ind_of_not hp, ind_of hq]; norm_num
    · rw [ind_of_not (by tauto), ind_of_not hp, ind_of_not hq]; norm_num

theorem ind_le_add (p q : Prop) : ind p ≤ ind (p ∧ ¬ q) + ind q := by
  by_cases hq : q
  · rw [ind_of hq]; linarith [ind_le_one p, ind_nonneg (p ∧ ¬ q)]
  · rw [ind_of_not hq, add_zero]; exact ind_mono fun hp => ⟨hp, hq⟩

theorem ind_not (p : Prop) : ind (¬ p) = 1 - ind p := by
  by_cases hp : p
  · rw [ind_of_not (not_not_intro hp), ind_of hp]; norm_num
  · rw [ind_of hp, ind_of_not hp]; norm_num

theorem ind_bool_false (b : Bool) : ind (b = false) = if b then 0 else 1 := by
  cases b
  · rw [ind_of rfl]; rfl
  · rw [ind_of_not (by decide)]; rfl

/-! ### Uniform probability and mass -/

variable [DecidableEq ι] [DecidableEq κ]

/-- Uniform probability of a predicate on the cube `ι → Bool`. -/
noncomputable def U (P : (ι → Bool) → Prop) : ℝ :=
  (∑ X, ind (P X)) / Fintype.card (ι → Bool)

/-- Mass of a predicate under the weights `ν`. -/
noncomputable def mass (ν : (ι → Bool) → ℝ) (P : (ι → Bool) → Prop) : ℝ :=
  ∑ X, ind (P X) * ν X

theorem card_pos : (0 : ℝ) < Fintype.card (ι → Bool) := by
  exact_mod_cast Fintype.card_pos

theorem U_congr {P Q : (ι → Bool) → Prop} (h : ∀ X, P X ↔ Q X) : U P = U Q := by
  rw [show P = Q from funext fun X => propext (h X)]

theorem mass_congr {ν : (ι → Bool) → ℝ} {P Q : (ι → Bool) → Prop} (h : ∀ X, P X ↔ Q X) :
    mass ν P = mass ν Q := by
  rw [show P = Q from funext fun X => propext (h X)]

theorem U_nonneg (P : (ι → Bool) → Prop) : 0 ≤ U P :=
  div_nonneg (sum_nonneg fun _ _ => ind_nonneg _) card_pos.le

theorem U_le_one (P : (ι → Bool) → Prop) : U P ≤ 1 := by
  unfold U
  rw [div_le_one card_pos]
  calc ∑ X, ind (P X) ≤ ∑ _X : ι → Bool, (1 : ℝ) := sum_le_sum fun _ _ => ind_le_one _
    _ = Fintype.card (ι → Bool) := by simp

theorem U_false : U (fun _ : ι → Bool => False) = 0 := by
  simp [U, ind_of_not]

theorem mass_false (ν : (ι → Bool) → ℝ) : mass ν (fun _ : ι → Bool => False) = 0 := by
  simp [mass, ind_of_not]

theorem U_or {P Q : (ι → Bool) → Prop} (h : ∀ X, ¬ (P X ∧ Q X)) :
    U (fun X => P X ∨ Q X) = U P + U Q := by
  unfold U
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun X _ => ind_or (h X)

theorem mass_or {ν : (ι → Bool) → ℝ} {P Q : (ι → Bool) → Prop} (h : ∀ X, ¬ (P X ∧ Q X)) :
    mass ν (fun X => P X ∨ Q X) = mass ν P + mass ν Q := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun X _ => by rw [ind_or (h X), add_mul]

theorem U_le_add (P Q : (ι → Bool) → Prop) :
    U P ≤ U (fun X => P X ∧ ¬ Q X) + U Q := by
  unfold U
  rw [← add_div, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ind_le_add _ _) card_pos.le

theorem U_not (P : (ι → Bool) → Prop) : U (fun X => ¬ P X) = 1 - U P := by
  unfold U
  simp only [ind_not, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [sub_div, div_self card_pos.ne']

theorem mass_mono {ν : (ι → Bool) → ℝ} (hν : ∀ X, 0 ≤ ν X) {P Q : (ι → Bool) → Prop}
    (h : ∀ X, P X → Q X) : mass ν P ≤ mass ν Q :=
  sum_le_sum fun X _ => mul_le_mul_of_nonneg_right (ind_mono (h X)) (hν X)

/-! ### Change of coordinates -/

/-- Reading the cube `κ → Bool` through a bijection `e : κ ≃ ι`. -/
def pullEquiv (e : κ ≃ ι) : (ι → Bool) ≃ (κ → Bool) where
  toFun x := fun j => x (e j)
  invFun X := fun i => X (e.symm i)
  left_inv x := by funext i; simp
  right_inv X := by funext j; simp

theorem U_pull (e : κ ≃ ι) (P : (κ → Bool) → Prop) :
    U (fun x : ι → Bool => P (fun j => x (e j))) = U P := by
  unfold U
  rw [Fintype.card_congr (pullEquiv e)]
  congr 1
  exact Fintype.sum_equiv (pullEquiv e) _ _ fun _ => rfl

end DenseMcsp
