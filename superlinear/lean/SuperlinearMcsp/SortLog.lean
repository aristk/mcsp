/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.StageSort
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.Fintype.Sigma

/-!
# Existence and uniqueness of the three-stage sorting certificate

All three address-map pairs, the first sorted rows and the padded
intermediate runs are private. The final output is supplied to the
checker. Every real record has a distinct key, obtained in applications
by appending its original position.
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open ShiftLeg Router Padding Finset
open scoped Classical

variable {α : Type*} [LinearOrder α] {ℓ s t : ℕ}

deriving instance Fintype for Maps
deriving instance Fintype for Log

structure Witness (ℓ s t : ℕ) (α : Type*) where
  localRows : Data ℓ s α
  firstMaps : Word ℓ → Maps (s+s)
  log : Log ℓ s t α
  deriving Fintype

def Checks (e : Slots ℓ s t) (u v : Input ℓ s α) (w : Witness ℓ s t α) :=
  FirstTest u w.localRows w.firstMaps ∧
  Valid e (w.localRows ∘ (middle ℓ s).symm) (v ∘ finProdFinEquiv) w.log ∧
  increasing v

variable {u v : Input ℓ s α} {e : Slots ℓ s t} {w : Witness ℓ s t α}

theorem Checks.output (hu : Function.Injective u) (h : Checks e u v w) :
    v = u ∘ Tuple.sort u := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [first_forced hu h₁] at h₂
  refine same_order (increasing_iff.mp h₃)
    ((Tuple.monotone_sort _).strictMono_of_injective (hu.comp (Tuple.sort _).injective)) ?_
  intro a
  have he : (∃ i, (v ∘ finProdFinEquiv) i = a) ↔ ∃ j, outgoing u j = a :=
    (covers h₂ a).symm.trans (in_range u a)
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := he.mp ⟨finProdFinEquiv.symm i,by simp only
      [Function.comp_apply, Equiv.apply_symm_apply]⟩
    exact ⟨finProdFinEquiv z,hz⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨z,hz⟩ := he.mpr ⟨finProdFinEquiv.symm i,by simp only
      [outgoing,Function.comp_apply, Equiv.apply_symm_apply]⟩
    exact ⟨finProdFinEquiv z,hz⟩

theorem sorted_unique (e : Slots ℓ s t) (hu : Function.Injective u)
    (hsize : 2^ℓ * 2^ℓ ≤ s) (ht : 2*s / 2^ℓ ≤ t) :
    ∃! w, Checks e u (u ∘ Tuple.sort u) w := by
  obtain ⟨m,hm,hum⟩ := first_exists hu
  obtain ⟨c,hc,huc⟩ := legal e hu hsize ht
  have ho := increasing_iff.mpr ((Tuple.monotone_sort u).strictMono_of_injective
    (hu.comp (Tuple.sort u).injective))
  refine ⟨⟨firstRows u,m,c⟩,⟨hm,hc,ho⟩,?_⟩
  rintro ⟨z,m',c'⟩ ⟨h₁,h₂,_⟩
  obtain rfl : z = firstRows u := first_forced hu h₁
  rw [hum m' h₁, huc c' h₂]

theorem check_sum [Fintype α] (R : Type*) [Semiring R] (e : Slots ℓ s t)
    (hu : Function.Injective u) (v : Input ℓ s α)
    (hsize : 2^ℓ * 2^ℓ ≤ s) (ht : 2*s / 2^ℓ ≤ t) :
    (∑ w, if Checks e u v w then (1 : R) else 0) = if v = u ∘ Tuple.sort u then 1 else 0 := by
  by_cases hv : v = u ∘ Tuple.sort u
  · subst v
    obtain ⟨z,hz,he⟩ := sorted_unique e hu hsize ht
    rw [sum_eq_single z, ite_eq_left hz, ite_eq_left rfl]
    · exact fun i _ hi ↦ ite_eq_right (fun h ↦ hi (he i h))
    · exact fun hn ↦ (hn (mem_univ _)).elim
  · rw [ite_eq_right hv]
    exact sum_eq_zero fun _ _ ↦ ite_eq_right (fun h ↦ hv (Checks.output hu h))

end SuperlinearMcsp.ThreeStage
