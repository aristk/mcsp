/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Subcalls
import Mathlib.Data.Fintype.Pi

/-!
# One level of the two-child batch recursion

An assignment at the parent fixes every child input. In the case
where the forward child rejects, the product is zero regardless of
the behavior of the backward child outside its alphabet.
-/

noncomputable section

namespace SuperlinearMcsp.Subcalls

open Finset
open scoped Classical

structure Plan (K V J A R : Type) where
  factor : Call K V → A → R
  front : Call K V → A → Fin 8 → Call J V
  rear : Call K V → A → Fin 8 → Call J V

variable {K V J A R I U : Type} [CommRing R] [Fintype A]

def Plan.term (P : Plan K V J A R) (c : Call K V) (w : A) :=
  if BundleOK (P.front c w) ∧ BundleOK (P.rear c w) then P.factor c w else 0

structure Implements (P : Plan K V J A R) (L L' : Finset V) : Prop where
  sound : ∀ c, Admissible L c → (∑ w, P.term c w) = if Good c then 1 else 0
  front : ∀ c, Admissible L c → ∀ w, Within L' (P.front c w)
  rear : ∀ c, Admissible L c → ∀ w, BundleOK (P.front c w) → Within L' (P.rear c w)

abbrev Grouping (U I : Type) := U × Fin 4 ≃ I
abbrev Prefixes (J K : Type) := (Fin 4 × Fin 8) × J ≃ K

def child (g : Grouping U I) (e : Prefixes J K) (f : I → Fin 8 → Call J V) :=
  bundle e (fun i a ↦ f (g (i,a.1)) a.2)

variable {g : Grouping U I} {e : Prefixes J K} {f : I → Fin 8 → Call J V}

theorem child_within {L : Finset V} (h : ∀ i, Within L (f i)) : Within L (child g e f) :=
  bundle_within e (fun i a ↦ h (g (i,a.1)) a.2)

theorem child_ok : BundleOK (child g e f) ↔ ∀ i, BundleOK (f i) := by
  rw [child, bundle_iff]
  constructor
  · intro h i j
    obtain ⟨⟨k,a⟩,rfl⟩ := g.surjective i
    exact h k (a,j)
  · exact fun h k i ↦ h (g (k,i.1)) i.2

variable [Fintype I]

def node (P : Plan K V J A R) (g : Grouping U I) (e : Prefixes J K)
    (F G : (U → Call K V) → R) (c : I → Call K V) :=
  ∑ w : I → A, (∏ i, P.factor (c i) (w i)) *
    (F (child g e (fun i ↦ P.front (c i) (w i))) *
      G (child g e (fun i ↦ P.rear (c i) (w i))))

theorem prod_filter (b : I → Prop) [DecidablePred b] (v : I → R) :
    (∏ i, if b i then v i else 0) = if ∀ i, b i then ∏ i, v i else 0 := by
  by_cases h : ∀ i, b i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

variable {P : Plan K V J A R} {L L' : Finset V} {F G : (U → Call K V) → R}

theorem Implements.node (h : Implements P L L') (g : Grouping U I) (e : Prefixes J K)
    (hf : Exact L' F) (hg : Exact L' G) : Exact L (node P g e F G) := by
  intro c hc
  have he (w : I → A) :
      F (child g e (fun i ↦ P.front (c i) (w i))) *
        G (child g e (fun i ↦ P.rear (c i) (w i))) =
        if ∀ i, BundleOK (P.front (c i) (w i)) ∧ BundleOK (P.rear (c i) (w i))
          then 1 else 0 := by
    rw [ordered_product hf hg _ _ (child_within fun i ↦ h.front _ (hc i) _)
      (fun hh ↦ child_within fun i ↦ h.rear _ (hc i) _ (child_ok.mp hh i))]
    simp only [child_ok, forall_and]
  calc
    _ = ∑ w : I → A, ∏ i, P.term (c i) (w i) := by
      apply sum_congr rfl
      intro w _
      rw [he w]
      unfold Plan.term
      rw [prod_filter]
      split <;> simp
    _ = ∏ i, ∑ w, P.term (c i) w := (Fintype.prod_sum (fun i ↦ P.term (c i))).symm
    _ = _ := by
      simp_rw [fun i ↦ h.sound _ (hc i)]
      rw [prod_filter, prod_const_one]
      exact if_congr Iff.rfl rfl rfl

end SuperlinearMcsp.Subcalls
