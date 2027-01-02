/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Bands
import SuperlinearMcsp.Relay

/-!
# Composition of equality tests with unused wires fixed to zero

Each joint sums over a fresh intermediate word. Embedding the internal
wire indices into larger physical ports preserves the finite sum because
every assignment of the active bits has exactly one zero extension.
-/

noncomputable section

namespace SuperlinearMcsp.Equality

open Finset Flow
open scoped Classical

variable {X Y R I J : Type*} [CommSemiring R]

def Realizes [Fintype I] (K : X → X → I → R) :=
  ∀ x y, (∑ i, K x y i) = if x = y then 1 else 0

def join (K : X → X → I → R) (L : X → X → J → R)
    (x y : X) (z : X × I × J) := K x z.1 z.2.1 * L z.1 y z.2.2

def reverse (K : X → X → I → R) (x y : X) := K y x

variable [Fintype I] {K : X → X → I → R}

theorem Realizes.join [Fintype X] [Fintype J] {L : X → X → J → R}
    (hk : Realizes K) (hl : Realizes L) : Realizes (join K L) := by
  intro x y
  unfold Realizes at hk hl
  simp only [Fintype.sum_prod_type, Equality.join, ← mul_sum, ← sum_mul, hk, hl,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]

theorem Realizes.reverse (hk : Realizes K) : Realizes (reverse K) := by
  intro x y
  exact (hk y x).trans (if_congr eq_comm rfl rfl)

theorem Realizes.restrict (hk : Realizes K) {f : Y → X} (hf : Function.Injective f) :
    Realizes (fun y z ↦ K (f y) (f z)) := by
  intro y z
  exact (hk _ _).trans (if_congr hf.eq_iff rfl rfl)

section Ports

variable {A B : Type*}

def unpack (e : A ↪ B) (z : B → Bool) : A → Bool := fun i ↦ z (e i)

def Zeros (e : A ↪ B) (z : B → Bool) := ∀ j, (¬∃ i, e i = j) → z j = false

theorem unpack_pad (e : A ↪ B) (x : A → Bool) : unpack e (pad e x) = x :=
  funext (pad_at e x)

theorem zeros_iff (e : A ↪ B) (z : B → Bool) :
    Zeros e z ↔ pad e (unpack e z) = z := by
  constructor
  · intro h
    funext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      exact pad_at _ _ _
    · exact (pad_unused _ _ _ hj).trans (h j hj).symm
  · intro h j hj
    exact (congrFun h j).symm.trans (pad_unused _ _ _ hj)

def install (e : A ↪ B) (G : X → X → (A → Bool) → R) (x y : X) (z : B → Bool) :=
  if Zeros e z then G x y (unpack e z) else 0

theorem sum_install [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (e : A ↪ B)
    (G : X → X → (A → Bool) → R) (x y : X) :
    (∑ z, install e G x y z) = ∑ z, G x y z := by
  calc
    _ = ∑ z ∈ univ.image (pad e), install e G x y z := by
      symm
      apply sum_subset (subset_univ _)
      intro z _ hz
      have hh : ¬ Zeros e z := fun h ↦ hz (mem_image.mpr
        ⟨unpack e z, mem_univ _, (zeros_iff e z).mp h⟩)
      exact ite_eq_right hh
    _ = _ := by
      rw [sum_image (pad_injective e).injOn]
      refine sum_congr rfl fun z _ ↦ ?_
      have he : Zeros e (pad e z) := fun j hj ↦ pad_unused e z j hj
      rw [install, ite_eq_left he, unpack_pad]

theorem Realizes.install [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {G : X → X → (A → Bool) → R}
    (hk : Realizes G) (e : A ↪ B) : Realizes (install e G) :=
  fun x y ↦ (sum_install e G x y).trans (hk x y)

end Ports

variable {V E : Type*} {g : Graph V E}

def ordinary (R : Type*) [CommSemiring R] (p : I → Path g)
    (x y : I → Bool) (z : Passage p → Bool) :=
  relay R p x y (fun i j ↦ z ⟨i, j⟩)

theorem ordinary_exact (p : I → Path g) : Realizes (ordinary R p) := by
  intro x y
  let e : (Passage p → Bool) ≃ Carried p :=
    ⟨fun z i j ↦ z ⟨i, j⟩, fun z t ↦ z t.1 t.2, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (Equiv.sum_comp e (relay R p x y)).trans ?_
  rw [relay_exact]
  by_cases he : x = y <;> simp [he]

end SuperlinearMcsp.Equality
