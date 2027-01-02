/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.FactorLabel
import SuperlinearMcsp.XorNetwork

/-!
# From a local circuit to a repeated degree-three network (§8.1)

Messages are charged at both ends. All copies use identical factors,
with input bits assigned by the caller. Padding adds no new variables.
-/

noncomputable section

namespace SuperlinearMcsp.XorNetwork

open FactorNet ParityCost Router
open Research.B2 Research.LookupBank
open scoped Classical

variable {X M : Type} {ℓ c m : ℕ}

def lines (X : Type) : Ports (X → Bool) where
  live A x := ∀ i, (fun b ↦ x b i) ∈ A
  more hx hs := fun i ↦ hs (hx i)

variable [Fintype X] [Fintype M]

theorem local_graph {f : (X → Bool) → ZMod 2} (h : Computes (lines X) f c) :
    ∃ B : Net X (ZMod 2), B.order ≤ Fintype.card X + 4*c+2 ∧
      B.width ≤ 5*c+2 ∧ B.eval = f := by
  let e := Fintype.equivFin X
  let read (x : Fin (Fintype.card X) → Bool) := x ∘ e
  obtain ⟨r,g,hc,he⟩ := h.output read (fun _ hx i ↦ hx (e i))
  refine ⟨(test (ZMod 2) (Fintype.card X) r g).rename e.symm,?_,?_,?_⟩
  · change (test (ZMod 2) (Fintype.card X) r g).order ≤ _
    rw [test_order]
    omega
  · exact (test_width _ _).trans (by omega)
  · funext x
    let bits := List.ofFn (x ∘ e.symm)
    have hlen : bits.length = Fintype.card X := List.length_ofFn
    have hu : prefixBits (Fintype.card X) bits = x ∘ e.symm := by
      funext i
      simp [bits,prefixBits,List.getD_eq_getElem?_getD]
    have hv : read (x ∘ e.symm) = x := by funext i; simp [read]
    rw [Net.rename_eval,← hu, FactorNet.run g bits hlen,he bits hlen,hu,hv]

theorem compile (d : M → Word ℓ) {f : (Interface X M → Bool) → ZMod 2}
    (h : Computes (lines (Interface X M)) f c)
    (room : Fintype.card X + 2*Fintype.card M + 4*c + 2 ≤ m) :
    ∃ B : Net (Interface X M) (ZMod 2), B.order = m ∧ B.width ≤ 5*c+2 ∧
      (lift d B).order = 2^ℓ * m ∧
      (lift d B).width ≤ 2^ℓ * (Fintype.card M + (5*c+2)) ∧
      (lift d B).eval = contract d f := by
  obtain ⟨A,ha,hw,he⟩ := local_graph h
  have hn : A.order ≤ m := by
    refine ha.trans ?_
    simpa only [Interface,Fintype.card_sum,two_mul] using room
  obtain ⟨B,hb,hb',hv⟩ := A.pad hn
  refine ⟨B,hb,hb'.trans_le hw,?_,?_,?_⟩
  · rw [order,hb]
  · rw [width,hb']
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hw _)
  · funext x
    rw [eval,hv,he]

end SuperlinearMcsp.XorNetwork
