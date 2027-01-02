/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShiftBudget
import SuperlinearMcsp.Spread

/-!
# The fixed restoration graph and its local degree

The two uniform shift networks and the two copies of the permutation
multigraph have precisely the edge type used for the template capacities.
Each loop counts twice. Orientations of the balancing paths have no
effect on this degree count.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open ShiftLeg RouterIndex FactorNet Finset
open scoped Classical

variable {V E F : Type} [DecidableEq V]

def endsAt [Fintype E] (p : E × Fin 2 → V) (v : V) : ℕ :=
  ∑ e, ∑ k, if p (e,k) = v then 1 else 0

def together (p : E × Fin 2 → V) (q : F × Fin 2 → V) : (E ⊕ F) × Fin 2 → V :=
  fun i ↦ Sum.elim (fun e ↦ p (e,i.2)) (fun e ↦ q (e,i.2)) i.1

theorem ends_add [Fintype E] [Fintype F] (p : E × Fin 2 → V) (q : F × Fin 2 → V)
    (v : V) : endsAt (together p q) v = endsAt p v + endsAt q v := by
  rw [endsAt, Fintype.sum_sum_type]
  rfl

theorem ends_count [Fintype E] (p : E × Fin 2 → V) (v : V) :
    endsAt p v = Fintype.card {i // p i = v} := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  rfl

def permEnds (π : Fin 48 → Equiv.Perm V) : (Fin 48 × V) × Fin 2 → V :=
  fun i ↦ if i.2 = 0 then i.1.2 else π i.1.1 i.1.2

theorem perm_degree [Fintype V] (π : Fin 48 → Equiv.Perm V) (v : V) :
    endsAt (permEnds π) v = 96 := by
  have he (j : Fin 48) : (∑ i : V, ∑ k : Fin 2, if permEnds π ((j,i), k) = v then 1 else 0) = 2 := by
    have hh := Equiv.sum_comp (π j) (fun u ↦ if u = v then 1 else 0)
    simp only [Fin.sum_univ_succ, permEnds, ↓reduceIte, Fin.succ_ne_zero, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Finset.sum_add_distrib, hh, Fintype.sum_ite_eq']
  rw [endsAt, Fintype.sum_prod_type]
  simp only [he]
  simp

variable {a j B : ℕ} {hp : 2^j ≤ a+j} (b : Realization hp B)

abbrev PhysicalEdges (b : Realization hp B) := Slot (Fin 48 × Site a j) b.net.E

def fixedGraph (π : Fin 48 → Equiv.Perm (Site a j)) : PhysicalEdges b × Fin 2 → Site a j :=
  let p := permEnds π
  let q := b.sites.location
  together (together p p) (together q q)

theorem shift_degree (hB : 1 ≤ B) (v : Site a j) :
    endsAt b.sites.location v ≤ 2^11 * B := by
  rw [ends_count]
  exact b.ends hB v

theorem fixed_degree (hB : 1 ≤ B) (π : Fin 48 → Equiv.Perm (Site a j)) (v : Site a j) :
    endsAt (fixedGraph b π) v ≤ 2 * 96 + 2 * (2^11 * B) := by
  simp only [fixedGraph, ends_add, perm_degree]
  have := shift_degree b hB v
  omega

/-- Include the application ports when reserving a power-of-two degree. -/
theorem degree_room (hB : 1 ≤ B) (π : Fin 48 → Equiv.Perm (Site a j)) (v : Site a j) :
    endsAt (fixedGraph b π) v + 8 < 2^16 * B := by
  have := fixed_degree b hB π v
  omega

end SuperlinearMcsp.Flow
