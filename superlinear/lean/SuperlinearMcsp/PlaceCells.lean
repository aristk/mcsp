/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SeparatePorts
import Mathlib.Data.Fintype.Prod

/-!
# Distributing factor cells among sites (§12.1)

A site reserves two boundary cells and k ordinary cells. Distinct ends
of an internal edge have distinct slots even when both are at one site.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet.Net

open Sum
open scoped Classical

variable {S R : Type} [Fintype S] {k : ℕ}

def reserve (i : S ⊕ S) : S × (Fin k ⊕ Bool) :=
  Sum.elim (fun a ↦ (a, inr false)) (fun a ↦ (a, inr true)) i

omit [Fintype S] in
theorem reserve_inj : Function.Injective (reserve (S := S) (k := k)) := by
  rintro (a | a) (b | b) <;> simp [reserve]

structure Placement (D : Net (S ⊕ S) R) (k : ℕ) where
  slot : D.V ↪ S × (Fin k ⊕ Bool)
  boundary : ∀ i, slot (D.outside i).1 = reserve i

variable {D : Net (S ⊕ S) R}

theorem placement (hs : D.Separate) (hc : D.order ≤ Fintype.card S * k) :
    Nonempty (Placement D k) := by
  let f : S ⊕ S → D.V := fun i ↦ (D.outside i).1
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card D.V ≤ Fintype.card (S × Fin k) by
      rwa [Fintype.card_prod, Fintype.card_fin])
  let g (v : D.V) : S × (Fin k ⊕ Bool) :=
    if h : ∃ i, f i = v then reserve h.choose else ((p v).1, inl (p v).2)
  have he (i) : g (f i) = reserve i := by
    have h : ∃ j, f j = f i := ⟨i,rfl⟩
    simp only [g, dite_eq_left h]
    exact congrArg reserve (hs.inj h.choose_spec)
  refine ⟨⟨⟨g,?_⟩,he⟩⟩
  intro u v huv
  by_cases hu : ∃ i, f i = u
  · obtain ⟨i,rfl⟩ := hu
    rw [he] at huv
    by_cases hv : ∃ j, f j = v
    · obtain ⟨j,rfl⟩ := hv
      rw [he] at huv
      exact congrArg f (reserve_inj huv)
    · simp only [g, dite_eq_right hv] at huv
      cases i <;> simp [reserve] at huv
  · by_cases hv : ∃ j, f j = v
    · obtain ⟨j,rfl⟩ := hv
      rw [he] at huv
      simp only [g, dite_eq_right hu] at huv
      cases j <;> simp [reserve] at huv
    · simp only [g, dite_eq_right hu, dite_eq_right hv, Prod.mk.injEq, Sum.inl.injEq] at huv
      exact p.injective (Prod.ext huv.1 huv.2)

namespace Placement

variable (b : Placement D k)

def site (v : D.V) := (b.slot v).1

def location (i : D.E × Fin 2) := b.site (D.endpoint i.1 i.2).1

theorem located {u : D.Port} {i : S ⊕ S} (h : D.label u = inl i) :
    b.site u.1 = Sum.elim id id i := by
  rw [← D.outside_unique h, site, b.boundary]
  cases i <;> rfl

theorem vertices (s : S) : Fintype.card {v // b.site v = s} ≤ k+2 := by
  let f : {v // b.site v = s} → Fin k ⊕ Bool := fun u ↦ (b.slot u.1).2
  have hf : Function.Injective f := by
    intro u v h
    exact Subtype.ext (b.slot.injective (Prod.ext (u.property.trans v.property.symm) h))
  simpa using Fintype.card_le_of_injective f hf

def portSlot (u : D.Port) : (Fin k ⊕ Bool) × Fin 3 :=
  ((b.slot u.1).2, u.2.castLE (D.cell u.1).degree)

theorem port_inj {u v : D.Port} (hs : b.site u.1 = b.site v.1)
    (hp : b.portSlot u = b.portSlot v) : u = v := by
  have he := b.slot.injective (Prod.ext hs (congrArg Prod.fst hp))
  rcases u with ⟨x,i⟩
  rcases v with ⟨y,j⟩
  change x = y at he
  subst y
  have h : i = j := Fin.castLE_injective (D.cell x).degree (congrArg Prod.snd hp)
  rw [h]

theorem ends (s : S) : Fintype.card {i // b.location i = s} ≤ (k+2)*3 := by
  let f : {i // b.location i = s} → (Fin k ⊕ Bool) × Fin 3 :=
    fun u ↦ b.portSlot (D.endpoint u.1.1 u.1.2)
  have hf : Function.Injective f := by
    intro u v h
    exact Subtype.ext (D.endpoint_injective
      (b.port_inj (u.property.trans v.property.symm) h))
  simpa using Fintype.card_le_of_injective f hf

end Placement

end SuperlinearMcsp.FactorNet.Net
