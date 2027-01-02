/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FactorNet
import Mathlib.Data.Fintype.EquivFin

/-!
# Port enumeration, multiplicities and loops

All labels are drawn from a tagged union of external and internal bits.
At a loop we still have two separate ports of the same cell.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet.Net

open scoped Classical

variable {X R : Type} [Fintype X] (D : Net X R)

abbrev Port := Σ v : D.V, Fin (D.cell v).size

def label (u : D.Port) := (D.cell u.1).port u.2

abbrev Ends (b : X ⊕ D.E) := {u : D.Port // D.label u = b}

theorem count (b : X ⊕ D.E) :
    Fintype.card (D.Ends b) = Sum.elim (fun _ ↦ 1) (fun _ ↦ 2) b := by
  let f : X ⊕ D.E → ℕ := fun a ↦ if a = b then 1 else 0
  have he : f = Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) := by
    funext a
    cases a <;> rfl
  calc
    _ = ∑ u, f (D.label u) := by rw [Fintype.card_subtype, Finset.card_filter]
    _ = ∑ v, (D.cell v).mass f := by rw [Fintype.sum_sigma]; rfl
    _ = (∑ i, f (Sum.inl i)) + 2 * ∑ e, f (Sum.inr e) := by
      nth_rw 1 [he]
      exact D.incidence _ _
    _ = _ := by cases b <;> simp [f]

def inputPort (i : X) : D.Ends (Sum.inl i) ≃ Fin 1 :=
  Fintype.equivFinOfCardEq (D.count (Sum.inl i))

def edgePorts (e : D.E) : D.Ends (Sum.inr e) ≃ Fin 2 :=
  Fintype.equivFinOfCardEq (D.count (Sum.inr e))

def endpoint (e : D.E) (k : Fin 2) : D.Port := ((D.edgePorts e).symm k).val

theorem label_endpoint (e : D.E) (k : Fin 2) : D.label (D.endpoint e k) = Sum.inr e :=
  ((D.edgePorts e).symm k).property

theorem distinct (e : D.E) : D.endpoint e 0 ≠ D.endpoint e 1 := by
  intro he
  exact (by decide : (0 : Fin 2) ≠ 1) ((D.edgePorts e).symm.injective (Subtype.ext he))

theorem endpoint_injective : Function.Injective (Function.uncurry D.endpoint) := by
  rintro ⟨e,i⟩ ⟨e',j⟩ h
  have ha := congrArg D.label h
  simp only [Function.uncurry, label_endpoint, Sum.inr.injEq] at ha
  subst e'
  exact congrArg (Prod.mk e) ((D.edgePorts e).symm.injective (Subtype.ext h))

theorem exhaust (e : D.E) {u : D.Port} (hu : D.label u = Sum.inr e) :
    ∃! k, D.endpoint e k = u := by
  let v : D.Ends (Sum.inr e) := ⟨u,hu⟩
  refine ⟨D.edgePorts e v, congrArg Subtype.val ((D.edgePorts e).symm_apply_apply v), ?_⟩
  intro k hk
  exact (D.edgePorts e).symm.injective
    ((Subtype.ext hk : (D.edgePorts e).symm k = v).trans
      ((D.edgePorts e).symm_apply_apply v).symm)

end SuperlinearMcsp.FactorNet.Net
