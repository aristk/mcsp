/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.XorCost

set_option linter.unusedSectionVars false

/-!
# The intersecting codes `E_a` for all powers of two, with their XOR cost (§4.1)
-/

namespace DenseMcsp

open Finset

theorem sparseMap_add {n h : ℕ} (ρ : Fin n → Fin 8 → Fin h) (x y : Fin n → ZMod 2) :
    sparseMap ρ (x + y) = sparseMap ρ x + sparseMap ρ y := by
  funext r
  simp only [sparseMap, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem append_add {m n : ℕ} (x y : Fin m → ZMod 2) (u v : Fin n → ZMod 2) :
    Fin.append (x + y) (u + v) = Fin.append x u + Fin.append y v := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

theorem stepMap_add (h Nh N' : ℕ) (ρ : Fin (2 * h) → Fin 8 → Fin h)
    (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2)) (hℰ : ∀ x y, ℰ (x + y) = ℰ x + ℰ y)
    (W : Fin N' → Fin (2 ^ 14) → Bool × Fin (2 * h + Nh)) (x y : Fin (2 * h) → ZMod 2) :
    stepMap h Nh N' ρ ℰ W (x + y) = stepMap h Nh N' ρ ℰ W x + stepMap h Nh N' ρ ℰ W y := by
  funext k
  simp only [stepMap, zvec, Pi.add_apply]
  rw [sparseMap_add, hℰ, append_add, mixVal_add]

/-- A code for length `a` of cost at most `(16 + 2^21) a`. -/
def CodeAt (a : ℕ) : Prop :=
  ∃ N : ℕ, N = 64 * a ∧ ∃ E : (Fin a → ZMod 2) → (Fin N → ZMod 2), IsCode a N E ∧
    (∀ x y, E (x + y) = E x + E y) ∧
    ∃ c : ℕ, HasCost E c ∧ c ≤ (16 + 2 ^ 21) * a

theorem isCode_repeat : IsCode 1 64 (fun x : Fin 1 → ZMod 2 => fun _ : Fin 64 => x 0) := by
  have key : ∀ x : Fin 1 → ZMod 2, x ≠ 0 → x 0 ≠ 0 := by
    intro x hx h0
    apply hx
    funext i
    have : i = 0 := Subsingleton.elim _ _
    subst this; simpa using h0
  refine ⟨?_, ?_⟩
  · intro x hx
    have hx0 := key x hx
    unfold wt
    have : (univ.filter fun _ : Fin 64 => x 0 ≠ 0) = univ := by
      ext k; simp [hx0]
    simp only [this, Finset.card_univ, Fintype.card_fin]
    omega
  · intro x y hx hy
    exact ⟨0, key x hx, key y hy⟩

theorem codeAt_one : CodeAt 1 := by
  refine ⟨64, rfl, fun x _ => x 0, isCode_repeat, fun x y => by funext k; simp, 0, ?_, by omega⟩
  have := HasCost.direct (fun x : Fin 1 → ZMod 2 => fun _ : Fin 64 => x 0) (fun _ => 0)
    (fun k => TreeCost.base _ ⟨0, rfl⟩)
  simpa using this

theorem codeAt_double (h : ℕ) (hh : 1 ≤ h) (hc : CodeAt h) : CodeAt (2 * h) := by
  obtain ⟨Nh, hNh, ℰ, hℰ, hadd, c, hcost, hcle⟩ := hc
  obtain ⟨ρ, W, hcode⟩ := code_step h Nh (128 * h) ℰ hℰ hh hNh rfl
  refine ⟨128 * h, by ring, stepMap h Nh (128 * h) ρ ℰ W, hcode,
    stepMap_add h Nh (128 * h) ρ ℰ hadd W, _, step_cost Nh (128 * h) ρ ℰ c hcost W, ?_⟩
  have : 128 * h * 2 ^ 14 = 2 ^ 21 * h := by ring
  nlinarith

theorem codeAt_pow (k : ℕ) : CodeAt (2 ^ k) := by
  induction k with
  | zero => simpa using codeAt_one
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have := codeAt_double (2 ^ k) h1 ih
    rwa [← pow_succ'] at this

end DenseMcsp
