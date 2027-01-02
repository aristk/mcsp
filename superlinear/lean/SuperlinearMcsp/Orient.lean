/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.PathDecomposition
import SuperlinearMcsp.FlowBudget

/-!
# Realizing the signed balancing flow as forward routes

Orientations are local data. The underlying edge labels stay fixed and the
total number of traversals uses the absolute current on the corresponding edge.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open Finset
open scoped Classical

universe u v
variable {V : Type u} {E : Type v} {I : Type*} {g : Graph V E}

def orient (g : Graph V E) (f : E → ℝ) : Graph V E :=
  ⟨fun e ↦ if 0 ≤ f e then g.src e else g.dst e,
   fun e ↦ if 0 ≤ f e then g.dst e else g.src e⟩

theorem orient_divergence [Fintype E] (g : Graph V E) (f : E → ℝ) (i : V) :
    divergence (orient g f) (fun e ↦ |f e|) i = divergence g f i := by
  rw [divergence, divergence, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases h : 0 ≤ f e
  · simp [orient, h, abs_of_nonneg h]
  · simp only [orient, ite_eq_right h, abs_of_neg (not_le.mp h)]
    split_ifs <;> ring

def visits (p : Path g) (e : E) := p.edges.count e

private theorem list_entries (l : List E) (e : E) :
    (l.map (fun x ↦ if x = e then (1 : ℝ) else 0)).sum = (l.count e : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = e
    · simp [h, ih, add_comm]
    · simp [h, ih]

variable [Fintype V] [Fintype E] [Fintype I] {a b : V → ℝ} {w : E → ℝ} {P : Routes g I}

theorem first_mass (hs : Supplies P a b w) (i : V) :
    (∑ j, if (P.path j).first = i then P.amount j else 0) = a i := by
  simpa [fees, charge, value, mul_ite, ite_mul] using
    hs (fun j ↦ if j = i then 1 else 0) (fun _ ↦ 0) (fun _ ↦ 0)

theorem last_mass (hs : Supplies P a b w) (i : V) :
    (∑ j, if (P.path j).last = i then P.amount j else 0) = b i := by
  simpa [fees, charge, value, mul_ite, ite_mul] using
    hs (fun _ ↦ 0) (fun j ↦ if j = i then 1 else 0) (fun _ ↦ 0)

theorem edge_mass (hs : Supplies P a b w) (e : E) :
    (∑ j, P.amount j * (visits (P.path j) e : ℝ)) = w e := by
  simpa [fees, charge, value, mul_ite, ite_mul, list_entries, visits] using
    hs (fun _ ↦ 0) (fun _ ↦ 0) (fun x ↦ if x = e then 1 else 0)

open Price

/-- All edge and vertex loads are exact. Reorienting the edges preserves
the common label set and the prices used by the integer templates. -/
theorem balancing_paths [Nonempty V] [DecidableEq V] {τ : Fin 48 → Equiv.Perm V}
    (h : Spreads τ) (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ (f : Fin 48 × V → ℝ) (J : Type u) (_ : Fintype J)
      (p : Routes (orient (permGraph τ) f) J),
      Supplies p a (fun _ ↦ mean a) (fun e ↦ |f e|) ∧
      (∑ e, |f e| ^ beta) ≤ (2 : ℝ) ^ 92 * (∑ i, a i ^ beta) := by
  obtain ⟨f, z, hf, hz, he⟩ := balancing h a ha
  have hd (i : V) : divergence (orient (permGraph τ) f) (fun e ↦ |f e|) i = a i - mean a :=
    (orient_divergence _ _ _).trans (hf i)
  have ho (e : Fin 48 × V) (hp : 0 < |f e|) :
      z ((orient (permGraph τ) f).dst e) < z ((orient (permGraph τ) f).src e) := by
    rcases e with ⟨j, i⟩
    by_cases hc : 0 ≤ f (j, i)
    · rw [abs_of_nonneg hc] at hp
      simpa only [orient, permGraph, ite_eq_left hc] using (hz j i).1 hp
    · simpa only [orient, permGraph, ite_eq_right hc] using (hz j i).2 (not_le.mp hc)
  obtain ⟨J, fint, p, hs⟩ :=
    decompose ha (fun _ ↦ mean_nonneg ha) (fun _ ↦ abs_nonneg _) hd ho
  exact ⟨f, J, fint, p, hs, he⟩

end SuperlinearMcsp.Flow
