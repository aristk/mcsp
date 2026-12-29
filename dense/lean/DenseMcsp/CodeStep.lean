/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Wiring
import DenseMcsp.SparseMap

set_option linter.unusedSectionVars false

/-!
# One level of the intersecting code `E_a` (§4.1)

For `a = 2h` the code is `x ↦ (mixVal (x, E_h(S x)) along a wiring W)`; the sparse map `S` and the
wiring exist by `exists_sparse` and `exists_wiring`.
-/

namespace DenseMcsp

open Finset

/-- Hamming weight of a vector over `𝔽₂`. -/
def wt {n : ℕ} (v : Fin n → ZMod 2) : ℕ := (univ.filter fun i => v i ≠ 0).card

/-- The code property: large weight on nonzero inputs and intersecting supports. -/
def IsCode (a N : ℕ) (E : (Fin a → ZMod 2) → (Fin N → ZMod 2)) : Prop :=
  (∀ x, x ≠ 0 → 8 * a ≤ wt (E x)) ∧
    ∀ x y, x ≠ 0 → y ≠ 0 → ∃ k, E x k ≠ 0 ∧ E y k ≠ 0

theorem wt_append_left {m n : ℕ} (x : Fin m → ZMod 2) (y : Fin n → ZMod 2) :
    wt x ≤ wt (Fin.append x y) := by
  classical
  unfold wt
  refine Finset.card_le_card_of_injOn (Fin.castAdd n) ?_ (Fin.castAdd_injective m n).injOn
  intro i hi
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
  simpa [Fin.append_left] using hi

theorem wt_append_right {m n : ℕ} (x : Fin m → ZMod 2) (y : Fin n → ZMod 2) :
    wt y ≤ wt (Fin.append x y) := by
  classical
  unfold wt
  refine Finset.card_le_card_of_injOn (Fin.natAdd m) ?_ (Fin.natAdd_injective n m).injOn
  intro i hi
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢
  simpa [Fin.append_right] using hi

section Step

variable (h Nh N' : ℕ)

/-- The intermediate word `(x, E_h(S x))`. -/
def zvec (ρ : Fin (2 * h) → Fin 8 → Fin h) (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2))
    (x : Fin (2 * h) → ZMod 2) : Fin (2 * h + Nh) → ZMod 2 :=
  Fin.append x (ℰ (sparseMap ρ x))

/-- One level of the code: every output bit is a mixture of `2^14` terms of `zvec`. -/
def stepMap (ρ : Fin (2 * h) → Fin 8 → Fin h) (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2))
    (W : Fin N' → Fin (2 ^ 14) → Bool × Fin (2 * h + Nh))
    (x : Fin (2 * h) → ZMod 2) : Fin N' → ZMod 2 :=
  fun k => mixVal (2 ^ 14) (zvec h Nh ρ ℰ x) (W k)

theorem zvec_weight (ρ : Fin (2 * h) → Fin 8 → Fin h) (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2))
    (hℰ : IsCode h Nh ℰ)
    (hρ : ∀ x : Fin (2 * h) → ZMod 2, x ≠ 0 → 128 * wt x ≤ h → sparseMap ρ x ≠ 0)
    (x : Fin (2 * h) → ZMod 2) (hx : x ≠ 0) :
    h ≤ 128 * wt (zvec h Nh ρ ℰ x) := by
  by_cases hA : 128 * wt x ≤ h
  · have h1 := hρ x hx hA
    have h2 := hℰ.1 _ h1
    have h3 := wt_append_right x (ℰ (sparseMap ρ x))
    unfold zvec
    omega
  · have h3 := wt_append_left x (ℰ (sparseMap ρ x))
    unfold zvec
    omega

theorem code_step (ℰ : (Fin h → ZMod 2) → (Fin Nh → ZMod 2)) (hℰ : IsCode h Nh ℰ)
    (hh : 1 ≤ h) (hNh : Nh = 64 * h) (hN' : N' = 128 * h) :
    ∃ (ρ : Fin (2 * h) → Fin 8 → Fin h)
      (W : Fin N' → Fin (2 ^ 14) → Bool × Fin (2 * h + Nh)),
      IsCode (2 * h) N' (stepMap h Nh N' ρ ℰ W) := by
  classical
  subst hNh hN'
  obtain ⟨ρ, hρ⟩ := exists_sparse h
  have hL : 0 < 2 * h + 64 * h := by omega
  have hZ : ∀ x : Fin (2 * h) → ZMod 2, x ≠ 0 → (64 : ℝ) / 33 ≤
      ((univ.filter fun c => zvec h (64 * h) ρ ℰ x c ≠ 0).card : ℝ) / ((2 * h + 64 * h : ℕ) : ℝ) *
        ((2 ^ 14 : ℕ) : ℝ) := by
    intro x hx
    have h1 := zvec_weight h (64 * h) ρ ℰ hℰ hρ x hx
    have h2 : (h : ℝ) ≤ 128 * (wt (zvec h (64 * h) ρ ℰ x) : ℝ) := by exact_mod_cast h1
    have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
    unfold wt at h2
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hsmall : (Fintype.card (Fin (2 * h) → ZMod 2) : ℝ) *
      (2 ^ (16 * h) * (13 / 16 : ℝ) ^ (128 * h)) +
      (Fintype.card (Fin (2 * h) → ZMod 2) : ℝ) ^ 2 * (7 / 8 : ℝ) ^ (128 * h) < 1 := by
    have := wiring_numeric (2 * h) (by omega)
    have e1 : 8 * (2 * h) = 16 * h := by ring
    have e2 : 64 * (2 * h) = 128 * h := by ring
    rw [e1, e2] at this
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    exact this
  obtain ⟨W, hW1, hW2⟩ := exists_wiring (X := Fin (2 * h) → ZMod 2) (L := 2 * h + 64 * h)
    (T := 2 ^ 14) (N := 128 * h) (w := 16 * h) hL (zvec h (64 * h) ρ ℰ) hZ hsmall
  refine ⟨ρ, W, ?_, ?_⟩
  · intro x hx
    have := hW1 x hx
    have hc : ∀ v : ZMod 2, v ≠ 0 ↔ v = 1 := by decide
    unfold wt
    have e : (univ.filter fun k => stepMap h (64 * h) (128 * h) ρ ℰ W x k ≠ 0) =
        univ.filter fun k => mixVal (2 ^ 14) (zvec h (64 * h) ρ ℰ x) (W k) = 1 := by
      ext k; simp [stepMap, hc]
    rw [e]; omega
  · intro x y hx hy
    obtain ⟨k, hk1, hk2⟩ := hW2 x y hx hy
    have hc : ∀ v : ZMod 2, v ≠ 0 ↔ v = 1 := by decide
    exact ⟨k, (hc _).2 hk1, (hc _).2 hk2⟩

end Step

end DenseMcsp
