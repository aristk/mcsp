/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Fibers
import DenseMcsp.Model
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finite.Basic

set_option linter.unusedSectionVars false

/-!
# Reducing a system of affine equations to a full-row-rank one

A cell `InCell E` of a system of `m` equations is either empty or the solution set of
`F x = b` for a surjective linear `F : 𝔽₂^ι → 𝔽₂^q` with `q ≤ m`: factor the coefficient map
through its range.
-/

namespace DenseMcsp

open Finset Module

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coefficient map of a system. -/
def sysMap (E : System ι) : (ι → ZMod 2) →ₗ[ZMod 2] (Fin E.length → ZMod 2) where
  toFun x k := ∑ i, (E.get k).1.coeff i * x i
  map_add' x y := by ext k; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.mul_sum, mul_left_comm]

/-- The right-hand side of a system. -/
def sysRhs (E : System ι) : Fin E.length → ZMod 2 := fun k => val (E.get k).2 - (E.get k).1.const

theorem bit_eq_iff (a : ZMod 2) (b : Bool) : decide (a = 1) = b ↔ a = val b := by
  revert a b
  unfold val
  decide

theorem inCell_iff (E : System ι) (X : ι → Bool) :
    InCell E X ↔ sysMap E (fun i => val (X i)) = sysRhs E := by
  unfold InCell
  constructor
  · intro h
    funext k
    have := h (E.get k) (List.get_mem _ _)
    have h2 := (bit_eq_iff _ _).mp this
    simp only [Form.value] at h2
    simp only [sysMap, sysRhs, LinearMap.coe_mk, AddHom.coe_mk]
    rw [eq_sub_iff_add_eq, add_comm]; exact h2
  · intro h p hp
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hp
    have := congrFun h k
    simp only [sysMap, sysRhs, LinearMap.coe_mk, AddHom.coe_mk] at this
    refine (bit_eq_iff _ _).mpr ?_
    simp only [Form.value]
    rw [add_comm]; exact (eq_sub_iff_add_eq.mp this)

end

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {m : ℕ}

/-- A solvable linear system is the solution set of a full-row-rank one. -/
theorem reduce_system (A : V →ₗ[K] (Fin m → K)) (t : Fin m → K) (ht' : ∃ x, A x = t) :
    ∃ (q : ℕ) (_ : q ≤ m) (F : V →ₗ[K] (Fin q → K)) (b : Fin q → K),
      Function.Surjective F ∧ ∀ x, A x = t ↔ F x = b := by
  have ht : t ∈ LinearMap.range A := ht'
  let W := LinearMap.range A
  let e : W ≃ₗ[K] (Fin (finrank K W) → K) := (Module.finBasis K W).equivFun
  refine ⟨finrank K W, ?_, e.toLinearMap ∘ₗ A.rangeRestrict, e ⟨t, ht⟩, ?_, fun x => ?_⟩
  · have := Submodule.finrank_le W
    simpa using this
  · exact e.surjective.comp A.surjective_rangeRestrict
  · simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
    rw [EmbeddingLike.apply_eq_iff_eq]
    constructor
    · intro h; apply Subtype.ext; simpa using h
    · intro h; simpa using congrArg Subtype.val h

end

section Mass

open Classical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem val_bijective : Function.Bijective val := by
  unfold val
  constructor <;> decide

/-- The coordinatewise value map is a bijection from bit vectors to `𝔽₂`-vectors. -/
noncomputable def valEquiv : (ι → Bool) ≃ (ι → ZMod 2) :=
  Equiv.arrowCongr (Equiv.refl ι) (Equiv.ofBijective val val_bijective)

theorem valEquiv_apply (X : ι → Bool) : valEquiv X = fun i => val (X i) := rfl

/-- The uniform mass of a full-rank cell is `2^{-q}`. -/
theorem U_fiber (q : ℕ) (F : (ι → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2))
    (hF : Function.Surjective F) (b : Fin q → ZMod 2) :
    U (fun X : ι → Bool => F (fun i => val (X i)) = b) = 1 / 2 ^ q := by
  have h1 : (univ.filter fun X : ι → Bool => F (fun i => val (X i)) = b).card =
      (univ.filter fun x : ι → ZMod 2 => F x = b).card := by
    refine Finset.card_bij (fun X _ => valEquiv X) (fun X hX => ?_) (fun X _ Y _ h => ?_)
      (fun x hx => ⟨valEquiv.symm x, ?_, by simp⟩)
    · simpa [valEquiv_apply] using hX
    · exact valEquiv.injective h
    · have e : (fun i => val (valEquiv.symm x i)) = x := valEquiv.apply_symm_apply x
      simpa [e] using hx
  have h2 : (univ.filter fun g : ι → ZMod 2 => F g = b).card * Fintype.card (Fin q → ZMod 2) =
      Fintype.card (ι → ZMod 2) := fiber_card_of_surj (F.toAddMonoidHom) hF b
  have hq : Fintype.card (Fin q → ZMod 2) = 2 ^ q := by simp [ZMod.card]
  have hι : Fintype.card (ι → ZMod 2) = 2 ^ Fintype.card ι := by simp [ZMod.card]
  have hι' : Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by simp
  have hs : ∑ X : ι → Bool, ind (F (fun i => val (X i)) = b) =
      ((univ.filter fun X : ι → Bool => F (fun i => val (X i)) = b).card : ℝ) := by
    simp only [ind]
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun X _ => by simp
  unfold U
  rw [hs, h1, hι']
  have h3 : ((univ.filter fun x : ι → ZMod 2 => F x = b).card : ℝ) * 2 ^ q = 2 ^ Fintype.card ι := by
    have := congrArg (Nat.cast (R := ℝ)) h2
    rw [hq, hι] at this
    push_cast at this
    simpa using this
  push_cast
  field_simp
  linarith

end Mass

section Cover

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A solvable system is a full-row-rank cell. -/
theorem cell_exists (E : System ι) (hsol : ∃ x, sysMap E x = sysRhs E) :
    ∃ (q : ℕ) (_ : q ≤ E.length) (F : (ι → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2))
      (b : Fin q → ZMod 2), Function.Surjective F ∧
        ∀ X : ι → Bool, InCell E X ↔ F (fun i => val (X i)) = b := by
  have h := reduce_system (K := ZMod 2) (V := ι → ZMod 2) (m := E.length) (sysMap E) (sysRhs E) hsol
  obtain ⟨q, hq, F, b, hF, hiff⟩ := h
  exact ⟨q, hq, F, b, hF, fun X => (inCell_iff E X).trans (hiff _)⟩

/-- The coverage hypothesis on full-row-rank cells gives the bound for every system of at most
`q0` equations. -/
theorem cell_mass_of_cover (ν : (ι → Bool) → ℝ) (hν : ∀ X, 0 ≤ ν X) (α : ℝ) (q0 : ℕ)
    (hcov : ∀ q ≤ q0, ∀ F : (ι → ZMod 2) →ₗ[ZMod 2] (Fin q → ZMod 2), Function.Surjective F →
      ∀ b : Fin q → ZMod 2,
        (1 - α) * (1 / 2 ^ q) ≤ mass ν (fun X : ι → Bool => F (fun i => val (X i)) = b))
    (E : System ι) (hE : E.length ≤ q0) :
    (1 - α) * U (InCell E) ≤ mass ν (InCell E) := by
  by_cases hsol : ∃ x, sysMap E x = sysRhs E
  · obtain ⟨q, hq, F, b, hF, hset⟩ := cell_exists E hsol
    rw [U_congr hset, U_fiber q F hF b]
    have hm : mass ν (InCell E) = mass ν (fun X : ι → Bool => F (fun i => val (X i)) = b) := by
      simp only [mass, hset]
    rw [hm]
    exact hcov q (hq.trans hE) F hF b
  · have hempty : ∀ X : ι → Bool, ¬ InCell E X := fun X h =>
      hsol ⟨_, ((inCell_iff E X).mp h)⟩
    have hU : U (InCell E) = 0 := by
      rw [U_congr (fun X => iff_false_intro (hempty X))]
      exact U_false
    rw [hU, mul_zero]
    unfold mass
    exact Finset.sum_nonneg fun X _ =>
      mul_nonneg (ind_nonneg _) (hν X)

end Cover

end DenseMcsp
