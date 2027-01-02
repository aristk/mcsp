/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LayoutFit

/-!
# One description language for all graphs at a given length

The plan and the arguments of the lookup table may depend on the
graph. The parser sees the plan separately from the external bits.
Only at the prepared input does the plan coincide with its own prefix.
-/

namespace SuperlinearMcsp.PreparedInput

open WordRead Accounting LaterScale LayoutFit PrimeScale
open SelfApplication VerifierGraph

variable {H₀ H C d c : ℕ}

abbrev Repeated (H₀ H : ℕ) := Graph (index H₀ H) H (m H₀ H)

structure Language where
  width : Bits → ℕ
  parse : Bits → Bits → Bits → Option Wiring

structure Description where
  plan : Bits
  kernel : Weighted.Kernel 2

def data (H₀ H d : ℕ) (u : Description) : Bits :=
  description u.kernel (format H d) H (wordIndex H) (Q H₀ H) u.plan []

def charge (H₀ H c : ℕ) := c * m H₀ H * Y H₀ H * U H * H

structure Valid (H₀ H d c : ℕ) (l : Language) (u : Description) : Prop where
  small : u.plan.length ≤ charge H₀ H c
  size : ∀ a, a.length = l.width u.plan → ∀ w,
    l.parse u.plan (data H₀ H d u) a = some w → Size H₀ H d c w

def Represents (d : ℕ) (l : Language) (u : Description) (G : Repeated H₀ H) :=
  ∀ D, D.length = Storage.capacity (Q H₀ H) H →
    G.eval D = WeightedForest.network u.kernel (format H d)
      (l.width u.plan) (l.parse u.plan D)

def Compresses (H₀ H d c : ℕ) (l : Language) :=
  ∀ G : Repeated H₀ H, ∃ u, Valid H₀ H d c l u ∧ Represents d l u G

def Implements (H₀ d c : ℕ) (l : Language) (machine : Machine H C) :=
  ∀ u, Valid H₀ H d c l u →
    let D := data H₀ H d u
    (ram machine.program machine.start H (wordIndex H) (Q H₀ H) D : ZMod 2) =
      evaluate (format H d) H (wordIndex H) (l.width u.plan) u.plan.length (l.parse u.plan) D

structure Capacity (H₀ H d c : ℕ) : Prop where
  bits : ∀ v : Bits, v.length ≤ charge H₀ H c →
    Room (format H d) H (wordIndex H) (Q H₀ H) 2 v []
  fits : Evaluator.Fits (format H d) H
  ready : ∀ w, Size H₀ H d c w → Forest.Ready w (format H d) H

theorem capacity (b : FirstScale.Fixed H₀) (d c : ℕ) :
    ∃ M, ∀ H, M ≤ H → Capacity H₀ H d c := by
  obtain ⟨N,hN⟩ := LayoutFit.ready c
  obtain ⟨L,hL⟩ := LayoutFit.table d
  obtain ⟨B,hB⟩ := LaterScale.storage b (max 16 c)
  refine ⟨N+L+B+4,?_⟩
  intro H hh
  obtain ⟨hf,hr⟩ := hL H (by omega)
  refine ⟨?_,hf,fun _ ↦ hN H (by omega) _ _ _⟩
  intro v hv
  obtain ⟨_,hl,hu⟩ := rounded (by omega : 2 ≤ H)
  constructor
  · have hs : charge H₀ H c ≤ charge H₀ H (max 16 c) := by
      unfold charge
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))))
    have he : wordWidth (wordIndex H) ≤ max 16 c * H :=
      hu.le.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
    simp only [List.length_nil,add_zero]
    rw [Nat.mul_comm (2^(H/2))]
    exact (Nat.add_le_add (hv.trans hs) (Nat.mul_le_mul_right _ he)).trans (hB H (by omega))
  · omega
  · exact (Nat.lt_two_pow_self (n := wordWidth (wordIndex H))).le.trans' (by omega)

theorem incompatible {l : Language} {machine : Machine H C} {G : Repeated H₀ H}
    (hh : 4 ≤ H) (hi : 2*index H₀ H+1 ≤ H) (hc : Capacity H₀ H d c)
    (hp : Implements H₀ d c l machine) (hg : Compresses H₀ H d c l)
    (hv : Equivalent machine.program machine.start G) : False := by
  obtain ⟨u,hu,he⟩ := hg G
  have hw := (rounded (by omega : 2 ≤ H)).2.1
  apply SelfApplication.incompatible u.kernel (hc.bits u.plan hu.small) hc.fits hh
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : index H₀ H ≤ H))
    (by omega : 2*H ≤ wordWidth (wordIndex H)) (l.parse u.plan) machine.program machine.start
    (width := l.width u.plan)
  · exact fun a ha w h ↦ hc.ready _ (hu.size a ha w h)
  · exact hp u hu
  · exact fun D hD ↦ (hv D hD).symm.trans (he D hD)

end SuperlinearMcsp.PreparedInput
