/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Stable
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Routing calls and disjoint concatenation

A call imposes an alphabet restriction only on its left data. Prefixing
both addresses by the interval number retains that restriction and makes
the route check equivalent to the conjunction of all small checks.
-/

noncomputable section

namespace SuperlinearMcsp.Subcalls

open Finset
open scoped Classical

structure Call (K V : Type*) where
  a : K → K
  p : K → K
  x : K → V
  y : K → V

variable {I J K U V W R : Type*}

def Good (c : Call K V) := Stable.Transfer c.a c.p c.x c.y

def Admissible (L : Finset V) (c : Call K V) := ∀ i, c.x i ∈ L

def pad (K : Type*) (v : V) : Call K V := ⟨id,id,fun _ ↦ v,fun _ ↦ v⟩

@[simp] theorem good_pad (K : Type*) (v : V) : Good (pad K v) := fun _ ↦ ⟨rfl,rfl⟩

def relabel (e : J ≃ K) (c : Call J V) : Call K V :=
  ⟨e ∘ c.a ∘ e.symm, e ∘ c.p ∘ e.symm,c.x ∘ e.symm,c.y ∘ e.symm⟩

theorem good_relabel (e : J ≃ K) (c : Call J V) : Good (relabel e c) ↔ Good c := by
  constructor
  · intro h j
    simpa [relabel] using h (e j)
  · intro h j
    obtain ⟨i,rfl⟩ := e.surjective j
    simpa [relabel] using h i

def concatenate (c : I → Call J V) : Call (I × J) V :=
  ⟨fun p ↦ (p.1,(c p.1).a p.2),fun p ↦ (p.1,(c p.1).p p.2),
    fun p ↦ (c p.1).x p.2,fun p ↦ (c p.1).y p.2⟩

theorem good_concat (c : I → Call J V) : Good (concatenate c) ↔ ∀ i, Good (c i) := by
  constructor
  · intro h i j
    exact ⟨congrArg Prod.snd (h (i,j)).1,(h (i,j)).2⟩
  · rintro h ⟨i,j⟩
    exact ⟨Prod.ext rfl (h i j).1,(h i j).2⟩

def BundleOK (c : I → Call K V) := ∀ i, Good (c i)
def Within (L : Finset V) (c : I → Call K V) := ∀ i, Admissible L (c i)

def bundle (e : I × J ≃ K) (c : U → I → Call J V) : U → Call K V :=
  fun i ↦ relabel e (concatenate (c i))

theorem bundle_iff (e : I × J ≃ K) (c : U → I → Call J V) :
    BundleOK (bundle e c) ↔ ∀ i, BundleOK (c i) := by
  simp only [BundleOK, bundle, good_relabel, good_concat]

theorem bundle_within (e : I × J ≃ K) {c : U → I → Call J V} {L : Finset V}
    (h : ∀ i, Within L (c i)) : Within L (bundle e c) :=
  fun i j ↦ h i (e.symm j).1 (e.symm j).2

def Exact [Zero R] [One R] (L : Finset V) (F : (I → Call K V) → R) :=
  ∀ c, Within L c → F c = if BundleOK c then 1 else 0

/-- Only the first family needs an unconditional range proof. In the
false branch nothing is ever inferred about the second answer. -/
theorem ordered_product [MulZeroOneClass R] {L : Finset V}
    {F G : (I → Call K V) → R} (hf : Exact L F) (hg : Exact L G)
    (a b : I → Call K V) (ha : Within L a) (hb : BundleOK a → Within L b) :
    F a * G b = if BundleOK a ∧ BundleOK b then 1 else 0 := by
  rw [hf a ha]
  by_cases h : BundleOK a
  · rw [hg b (hb h)]
    simp [h]
  · simp [h]

theorem one_field {a p : K → K} {x y : K → U} (f : U ↪ V) :
    Good (⟨a,p,f ∘ x,f ∘ y⟩ : Call K V) ↔ Stable.Transfer a p x y := by
  exact ⟨fun h j ↦ ⟨(h j).1, f.injective (h j).2⟩,fun h ↦ h.map f⟩

end SuperlinearMcsp.Subcalls
