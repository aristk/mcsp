/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WordRecovery
import SuperlinearMcsp.Commutation

/-!
# Transferring one bit permutation to one map on words

The coordinate convention is arbitrary. A bijection identifies the binary
cube with bit positions in words. The resulting word map need not be
injective. It works simultaneously for the entire family of masks.
-/

noncomputable section

namespace SuperlinearMcsp.Disagreements

open Finset
open scoped Classical

variable {X Y K W : Type*}

def conjugate (e : X ≃ Y) (p : Equiv.Perm X) := (e.symm.trans p).trans e

def pull (e : X ≃ Y) (f : Y → Y) : X → X := fun x ↦ e.symm (f (e x))

theorem bit_equiv (e : X ≃ Y) (a b : X) : bit (e a) (e b) = bit a b := by
  by_cases h : a = b
  · simp [h]
  · rw [bit_of_ne h, bit_of_ne (e.injective.ne h)]

variable [Fintype X] [Fintype Y]

theorem pull_dist (e : X ≃ Y) (f g : Y → Y) :
    dist (pull e f) (pull e g) = dist f g := by
  simp only [dist, pull, bit_equiv]
  exact Equiv.sum_comp e (fun y ↦ bit (f y) (g y))

theorem conjugate_defect (e : X ≃ Y) (p : Equiv.Perm X) (q : Equiv.Perm Y) :
    defect (conjugate e p) q = defect p (conjugate e.symm q) := by
  unfold defect
  rw [← pull_dist e]
  have h₁ : pull e (conjugate e p ∘ q) = p ∘ conjugate e.symm q := by
    funext x
    simp [pull, conjugate]
  have h₂ : pull e (q ∘ conjugate e p) = conjugate e.symm q ∘ p := by
    funext x
    simp [pull, conjugate]
  rw [h₁, h₂]

omit [Fintype X] [Fintype Y] in
theorem reverse_conjugate (e : X ≃ Y) (p : Equiv.Perm X) : pull e (conjugate e p) = p := by
  funext x
  simp [pull, conjugate]

variable [Fintype K] [Fintype W]

def inner (e : X ≃ K × W) (τ : Equiv.Perm W) := conjugate e.symm (lift K τ)

def outer (e : X ≃ K × W) (p : K → K) := pull e (words W p)

variable [DecidableEq X] [DecidableEq K] [DecidableEq W] [Nonempty K]

theorem common_word {τ : Fin 48 → Equiv.Perm W} (he : Flow.Spreads τ) (hr : Rigid τ)
    (e : X ≃ K × W) (f : Equiv.Perm X) {δ : ℝ} (hd : 0 ≤ δ)
    (x y : Binary X → Binary X)
    (near : (∑ s, (dist s (x s) : ℝ)) ≤ Fintype.card (Binary X) * δ)
    (basic : ∀ s, (dist (x s ∘ f) (y s) : ℝ) ≤ 2 ^ 17 * δ)
    (shifted : ∀ j s, (dist ((x s ∘ inner e (τ j)) ∘ f) (y s ∘ inner e (τ j)) : ℝ) ≤
      2 ^ 17 * δ) :
    ∃ p : K → K, ∀ b c : Binary X, (dist (b ∘ f) c : ℝ) ≤ 2 ^ 17 * δ →
      (dist (b ∘ outer e p) c : ℝ) ≤ 2 ^ 42 * δ := by
  let g := conjugate e f
  have hc (j : Fin 48) : (defect g (lift K (τ j)) : ℝ) ≤ 2 ^ 20 * δ := by
    rw [conjugate_defect]
    exact commute hd f (inner e (τ j)) x y near basic (shifted j)
  have hh : (errors g τ : ℝ) ≤ 2 ^ 26 * δ := by
    have := sum_le_sum (s := univ) (fun j _ ↦ hc j)
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at this
    rw [errors, Nat.cast_sum]
    push_cast at this
    linarith
  obtain ⟨p, hp⟩ := recover he hr g
  have h₀ : dist f (outer e p) ≤ 2 ^ 15 * errors g τ := by
    rwa [outer, ← reverse_conjugate e f, pull_dist]
  have h₁ : (dist f (outer e p) : ℝ) ≤ 2 ^ 15 * (errors g τ : ℝ) := by exact_mod_cast h₀
  refine ⟨p, ?_⟩
  intro b c hb
  have h₂ := (triangle (b ∘ outer e p) (b ∘ f) c).trans
    (Nat.add_le_add_right (left_comp (outer e p) f b) _)
  rw [dist_symm (outer e p) f] at h₂
  have h₃ := (Nat.cast_le (α := ℝ)).mpr h₂
  rw [Nat.cast_add] at h₃
  linarith

end SuperlinearMcsp.Disagreements
