/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphEnergy
import SuperlinearMcsp.ParallelEnergy

/-!
# Finite sums with common layouts

A layout selects just a base graph with numbered ports and shifts.
Different terms can have the same layout. The width and the local
factor at each position may still vary between these terms.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork

open Router Shape
open scoped Classical

structure Family (R V E : Type) (p d : ℕ) where
  Layout : Type
  [layouts : Fintype Layout]
  Term : Type
  [terms : Fintype Term]
  graph : Layout → Shape V E p d
  which : Term → Layout
  width : Term → Width p E
  factors : Term → Factor p d V R

attribute [instance] Family.layouts Family.terms

namespace Family

variable {V E R : Type} {p d D k : ℕ}
variable (A : Family R V E p d)

def shape (i : A.Term) := A.graph (A.which i)

def count := Fintype.card A.Layout

def Open := ∀ j e, ¬ (A.graph j).closed e

def Bound (m : ℕ) := ∀ i e, A.width i e ≤ m

def expand (hk : D = d*k)
    (F : A.Term → Factor p D V R) : Family R V (E × Fin k) p D where
  Layout := A.Layout
  Term := A.Term
  graph j := (A.graph j).parallelGraph hk
  which := A.which
  width i := parallelWidth (A.width i) k
  factors := F

def single (G : Shape V E p d) (w : Width p E) (F : Factor p d V R) :
    Family R V E p d where
  Layout := Unit
  Term := Unit
  graph _ := G
  which _ := ()
  width _ := w
  factors _ := F

variable [Fintype V] [Fintype E]

def positions (_A : Family R V E p d) := Fintype.card (Group p V)

def EnergyBound (b : ℝ) := ∀ i, (A.shape i).energy (A.width i) ≤ b

variable [CommSemiring R]

def value : R := ∑ i, (A.shape i).eval (A.width i) (A.factors i)

theorem single_value (G : Shape V E p d) (w : Width p E) (F : Factor p d V R) :
    (single G w F).value = G.eval w F := by
  change (∑ _ : Unit, G.eval w F) = _
  simp

def absorb (r : Word p) : Family R V E p d where
  Layout := A.Layout
  Term := A.Term
  graph j := (A.graph j).residual r
  which := A.which
  width i := (A.shape i).remain (A.width i)
  factors i := (A.shape i).absorb (A.width i) (A.factors i)

theorem absorb_value (r : Word p) : (A.absorb r).value = A.value :=
  Fintype.sum_congr _ _ fun i ↦ ((A.shape i).absorb_eval (A.width i) r (A.factors i)).symm

omit [Fintype V] in
theorem absorb_open {r : Word p} (hr : r ≠ 0) : (A.absorb r).Open :=
  fun i ↦ (A.graph i).residual_open hr

omit [Fintype V] in
theorem absorb_bound (r : Word p) {m : ℕ} (hm : A.Bound m) : (A.absorb r).Bound m :=
  fun i e ↦ ((A.shape i).remain_le (A.width i) e).trans (hm i e)

theorem absorb_energy (r : Word p) {b : ℝ} (hb : A.EnergyBound b) :
    (A.absorb r).EnergyBound b :=
  fun i ↦ ((A.shape i).residual_energy (A.width i) r).trans (hb i)

theorem expand_exists (hk : D = d*k) (h : 0 < k) {m : ℕ} {b : ℝ}
    (hm : A.Bound m) (hb : A.EnergyBound b) :
    ∃ B : Family R V (E × Fin k) p D, B.value = A.value ∧ B.count = A.count ∧
      B.Bound m ∧ B.EnergyBound (b + (D:ℝ)^Price.beta * (A.positions:ℝ)^Price.beta) := by
  choose F hF using fun i ↦ (A.shape i).parallel_eval hk (A.width i) h (A.factors i)
  refine ⟨A.expand hk F,Fintype.sum_congr _ _ hF,rfl,?_,?_⟩
  · exact fun i ↦ parallel_bound (A.width i) h (hm i)
  · intro i
    exact ((A.shape i).parallel_energy hk (A.width i) h).trans (add_le_add (hb i) le_rfl)

end Family

end SuperlinearMcsp.RegularNetwork
