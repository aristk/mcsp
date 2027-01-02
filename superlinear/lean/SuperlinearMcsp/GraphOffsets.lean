/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.RegularNetwork
import SuperlinearMcsp.ColorChoice

/-!
# Choosing vertex offsets and linear maps on a graph with repeated slots

All constraints at a vertex are indexed by its own ports. Parallel
edges give at most one constraint per port. Each loop gives a single
constraint, indexed by its first port.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Color ColorChoice
open scoped Classical

variable {V E : Type} {p d k n m : ℕ}

def other (b : Fin 2) : Fin 2 := if b = 0 then 1 else 0

@[simp] theorem other_zero : other 0 = 1 := rfl
@[simp] theorem other_one : other 1 = 0 := rfl

variable (S : Shape V E p d)

def endpoint (e : E) (b : Fin 2) := (S.port (e,b)).1

def adjacent (v : V) (j : Fin d) : V :=
  let u := S.port.symm (v,j)
  S.endpoint u.1 (other u.2)

variable (rank : V ≃ Fin k) (r : E → Vec n)

def past (i : Fin k) (j : Fin d) : Fin k := rank (S.adjacent (rank.symm i) j)

def before (i : Fin k) := {j : Fin d // S.past rank i j < i}

def forbidden (i : Fin k) (j : S.before rank i) : Fin i.val × Vec n :=
  (⟨(S.past rank i j.val).val, j.property⟩, r (S.port.symm (rank.symm i,j.val)).1)

def incoming : Incoming k n := fun i ↦
  let _ : Fintype (S.before rank i) := by unfold before; infer_instance
  Finset.univ.image (S.forbidden rank r i)

theorem incoming_small (i : Fin k) : (S.incoming rank r i).card ≤ d := by
  let _ : Fintype (S.before rank i) := by unfold before; infer_instance
  exact Finset.card_image_le.trans (by
    rw [Finset.card_univ]
    simpa using Fintype.card_le_of_injective (fun j : S.before rank i ↦ j.val)
      Subtype.val_injective)

theorem oriented (c : Fin k → Vec n)
    (hc : ∀ i, ∀ u ∈ S.incoming rank r i, c (sourceAt i u.1) + c i + u.2 ≠ 0)
    (e : E) (b : Fin 2) (h : rank (S.endpoint e (other b)) < rank (S.endpoint e b)) :
    c (rank (S.endpoint e (other b))) + c (rank (S.endpoint e b)) + r e ≠ 0 := by
  let i := rank (S.endpoint e b)
  let j := (S.port (e,b)).2
  have ha : S.port.symm (rank.symm i,j) = (e,b) := by
    simp [i,j,endpoint]
  have hp : S.past rank i j = rank (S.endpoint e (other b)) := by
    simp only [past,adjacent,ha]
  let t : S.before rank i := ⟨j,hp.symm ▸ h⟩
  let _ : Fintype (S.before rank i) := by unfold before; infer_instance
  have hh := hc i (S.forbidden rank r i t) (Finset.mem_image_of_mem _
    (Finset.mem_univ _))
  change c (S.past rank i j) + c i + r (S.port.symm (rank.symm i,j)).1 ≠ 0 at hh
  rw [hp,ha] at hh
  exact hh

theorem offsets [Fintype V] (hsize : d < 2 ^ n) :
    ∃ c : V → Vec n, ∀ e, S.endpoint e 0 ≠ S.endpoint e 1 →
      c (S.endpoint e 0) + c (S.endpoint e 1) + r e ≠ 0 := by
  let ρ := Fintype.equivFin V
  obtain ⟨c,hc⟩ := exists_vertex_offsets _ _ d _ (S.incoming_small ρ r) hsize
  refine ⟨c ∘ ρ,?_⟩
  intro e he
  rcases lt_or_gt_of_ne (ρ.injective.ne he) with h|h
  · exact S.oriented ρ r c hc e 1 h
  · rw [add_comm ((c ∘ ρ) (S.endpoint e 0))]
    exact S.oriented ρ r c hc e 0 h

abbrev loops (v : V) := {e : E // S.endpoint e 0 = v ∧ S.endpoint e 1 = v}

theorem loop_bound [Fintype E] (v : V) : Fintype.card (S.loops v) ≤ d := by
  let a := fun e : S.loops v ↦ (S.port (e.val,0)).2
  have hi : Function.Injective a := by
    intro u t h
    have hu : S.port (u.val,0) = S.port (t.val,0) :=
      Prod.ext (u.property.1.trans t.property.1.symm) h
    exact Subtype.ext (congrArg Prod.fst (S.port.injective hu))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective a hi

theorem loop_maps [Fintype E] (δ : E → Mask n m) (hsize : 2^n = 2*d)
    (hzero : ∀ e, S.endpoint e 0 = S.endpoint e 1 →
      (δ e).r = 0 → (δ e).index = 0 → (δ e).s ≠ 0) :
    ∃ T : V → LinearVec m n, ∀ e, S.endpoint e 0 = S.endpoint e 1 →
      (δ e).r ≠ 0 ∨ (δ e).r = 0 ∧ (δ e).s + T (S.endpoint e 0) (δ e).index ≠ 0 := by
  have h (v : V) : ∃ T : LinearVec m n, ∀ e : S.loops v, (δ e.val).r ≠ 0 ∨
      (δ e.val).r = 0 ∧ (δ e.val).s + T (δ e.val).index ≠ 0 := by
    let a := Fintype.equivFin (S.loops v)
    obtain ⟨T,hT⟩ := exists_linear_map_avoiding_loops _ m n d
      (fun i ↦ δ (a.symm i).val) (S.loop_bound v) hsize (by
        intro i
        exact hzero _ ((a.symm i).property.1.trans (a.symm i).property.2.symm))
    exact ⟨T,fun e ↦ by simpa only [Equiv.symm_apply_apply] using hT (a e)⟩
  choose T hT using h
  exact ⟨T,fun e he ↦ hT _ ⟨e,rfl,he.symm⟩⟩

end SuperlinearMcsp.RegularNetwork.Shape
