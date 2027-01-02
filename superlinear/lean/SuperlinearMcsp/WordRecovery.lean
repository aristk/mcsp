/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FrequentColor

/-!
# Recovering whole words from an approximate commutant

The first component supplies a most frequent destination for each word.
On positions with that destination the second component is injective and
extends to a permutation. The second property of the 48 permutations
then forces this local permutation to be close to the identity.
-/

noncomputable section

namespace SuperlinearMcsp.Disagreements

open Finset
open scoped Classical

variable {W K : Type*}

def lift (K : Type*) (p : Equiv.Perm W) : Equiv.Perm (K × W) :=
  Equiv.prodCongr (Equiv.refl K) p

def blocks (p : K → K) (φ : K → Equiv.Perm W) : K × W → K × W :=
  fun i ↦ (p i.1, φ i.1 i.2)

def words (W : Type*) (p : K → K) : K × W → K × W := fun i ↦ (p i.1, i.2)

variable [Fintype W]

def Rigid (τ : Fin 48 → Equiv.Perm W) :=
  ∀ p : Equiv.Perm W, dist p id ≤ 24 * (∑ j, defect p (τ j))

theorem row (r : W → K × W) (hr : Function.Injective r) (c : K) :
    ∃ p : Equiv.Perm W,
      dist r (fun i ↦ (c, p i)) ≤ dist (Prod.fst ∘ r) (fun _ ↦ c) := by
  let S := {i : W // (r i).1 = c}
  let y (i : S) := (r i.val).2
  have hy : Function.Injective y := by
    intro i j h
    exact Subtype.ext (hr (Prod.ext (i.property.trans j.property.symm) h))
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair (fun i : S ↦ i.val) y Subtype.val_injective hy
  refine ⟨p, sum_le_sum fun i _ ↦ ?_⟩
  change bit (r i) (c, p i) ≤ bit (r i).1 c
  by_cases he : (r i).1 = c
  · have hri : r i = (c, p i) := Prod.ext he (hp ⟨i, he⟩).symm
    rw [hri, bit_self]
    exact Nat.zero_le _
  · rw [bit_of_ne he]
    unfold bit
    split <;> omega

variable [Fintype K]

def errors (f : K × W → K × W) (τ : Fin 48 → Equiv.Perm W) :=
  ∑ j, defect f (lift K (τ j))

theorem block_defect (p : K → K) (φ : K → Equiv.Perm W) (σ : Equiv.Perm W) :
    defect (blocks p φ) (lift K σ) = ∑ k, defect (φ k) σ := by
  unfold defect
  rw [dist_prod]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  change bit (p k, φ k (σ i)) (p k, σ (φ k i)) = bit (φ k (σ i)) (σ (φ k i))
  simp [bit]

theorem block_distance (p : K → K) (φ : K → Equiv.Perm W) :
    dist (blocks p φ) (words W p) = ∑ k, dist (φ k) id := by
  rw [dist_prod]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  change bit (p k, φ k i) (p k, i) = bit (φ k i) i
  simp [bit]

theorem local_errors {τ : Fin 48 → Equiv.Perm W} (h : Rigid τ)
    (p : K → K) (φ : K → Equiv.Perm W) :
    dist (blocks p φ) (words W p) ≤ 24 * errors (blocks p φ) τ := by
  rw [block_distance]
  simp only [errors, block_defect]
  rw [sum_comm (f := fun j k ↦ defect (φ k) (τ j)), mul_sum]
  exact sum_le_sum fun k _ ↦ h (φ k)

theorem errors_perturb (τ : Fin 48 → Equiv.Perm W) (f g : K × W → K × W) :
    errors g τ ≤ errors f τ + 96 * dist f g := by
  have h := sum_le_sum (s := univ) (fun j _ ↦ perturb f g (lift K (τ j)))
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at h
  unfold errors
  omega

variable [Nonempty K] [DecidableEq K] [DecidableEq W]

theorem coarse {τ : Fin 48 → Equiv.Perm W} (h : Flow.Spreads τ)
    (f : Equiv.Perm (K × W)) :
    ∃ (p : K → K) (φ : K → Equiv.Perm W),
      dist f (blocks p φ) ≤ 10 * errors f τ := by
  let r (k : K) (i : W) := f (k,i)
  have hr (k : K) : Function.Injective (r k) :=
    fun _ _ he ↦ congrArg Prod.snd (f.injective he)
  choose p hp using fun k ↦ frequent h (Prod.fst ∘ r k)
  choose φ hφ using fun k ↦ row (r k) (hr k) (p k)
  refine ⟨p, φ, ?_⟩
  rw [dist_prod]
  calc
    _ ≤ ∑ k, 10 * ∑ j, dist ((Prod.fst ∘ r k) ∘ τ j) (Prod.fst ∘ r k) :=
      sum_le_sum fun k _ ↦ (hφ k).trans (hp k)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro j _
      rw [defect, dist_prod]
      apply sum_le_sum
      intro k _
      exact left_comp (fun i ↦ f (k, τ j i)) (fun i ↦ lift K (τ j) (f (k,i))) Prod.fst

theorem recover {τ : Fin 48 → Equiv.Perm W} (he : Flow.Spreads τ) (hr : Rigid τ)
    (f : Equiv.Perm (K × W)) : ∃ p : K → K, dist f (words W p) ≤ 2 ^ 15 * errors f τ := by
  obtain ⟨p, φ, hp⟩ := coarse he f
  refine ⟨p, ?_⟩
  have h₁ := errors_perturb τ f (blocks p φ)
  have h₂ := local_errors hr p φ
  have h₃ := triangle f (blocks p φ) (words W p)
  omega

end SuperlinearMcsp.Disagreements
