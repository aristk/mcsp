/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleEnds
import SuperlinearMcsp.RegularNetwork

/-!
# Completing the slots of an even degree graph

External ports receive their data locally. All remaining unoccupied slots
can be paired with one another. Each added edge has width zero.
-/

noncomputable section

namespace SuperlinearMcsp.PortPadding

open FactorNet BundleEnds XorNetwork
open scoped Classical

variable {V E X M R : Type} {d : ℕ}

theorem complete [Fintype V] [Fintype E] (hd : 2 ∣ d)
    (a : E × Fin 2 ↪ V × Fin d) :
    ∃ n : ℕ, ∃ t : (E ⊕ Fin n) × Fin 2 ≃ V × Fin d,
      ∀ e k, t (.inl e,k) = a (e,k) := by
  let W := {u // u ∉ Set.range a}
  let big := Equiv.ofInjective a a.injective
  let n := Fintype.card W / 2
  have he : Fintype.card W = Fintype.card V * d - Fintype.card E * 2 := by
    unfold W
    rw [Fintype.card_subtype_compl,← Fintype.card_congr big]
    simp
  have hc : Fintype.card (Fin n × Fin 2) = Fintype.card W := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have hv := dvd_mul_of_dvd_right hd (Fintype.card V)
    unfold n
    omega
  let pair : Fin n × Fin 2 ≃ W := Fintype.equivOfCardEq hc
  let t := (Equiv.sumProdDistrib E (Fin n) (Fin 2)).trans
    ((Equiv.sumCongr big pair).trans (Equiv.sumCompl (fun u ↦ u ∈ Set.range a)))
  exact ⟨n,t,fun _ _ ↦ rfl⟩

variable [Fintype X] [Fintype M] (D : Net (Interface X M) R) (hd : 3 ≤ d)

def place : D.Port ↪ D.V × Fin d where
  toFun u := (u.1,u.2.castLE ((D.cell u.1).degree.trans hd))
  inj' := by
    rintro ⟨v,j⟩ ⟨t,k⟩ he
    have hv : v = t := congrArg Prod.fst he
    subst t
    have hh := congrArg (fun x ↦ x.2.val) he
    exact congrArg (Sigma.mk v) (Fin.ext hh)

def occupied : (M ⊕ D.E) × Fin 2 ↪ D.V × Fin d where
  toFun u := place D hd ((index D).symm (.inr u))
  inj' := fun _ _ he ↦ Sum.inr.inj ((index D).symm.injective ((place D hd).injective he))

abbrev Ports (n : ℕ) := ((M ⊕ D.E) ⊕ Fin n) × Fin 2 ≃ D.V × Fin d

def Agrees {n : ℕ} (t : Ports (d := d) D n) :=
  ∀ e k, t (.inl e,k) = occupied D hd (e,k)

theorem exists_ports (h : 2 ∣ d) : ∃ n, ∃ t : Ports (d := d) D n, Agrees D hd t :=
  complete h (occupied D hd)

theorem at_port {n : ℕ} {t : Ports (d := d) D n} (ht : Agrees D hd t)
    (v : D.V) (j : Fin (D.cell v).size) (e : M ⊕ D.E) (k : Fin 2)
    (h : index D ⟨v,j⟩ = .inr (e,k)) :
    t (.inl e,k) = (v, j.castLE ((D.cell v).degree.trans hd)) := by
  rw [ht]
  change place D hd ((index D).symm (.inr (e,k))) = _
  rw [← h,Equiv.symm_apply_apply]
  rfl

end SuperlinearMcsp.PortPadding
