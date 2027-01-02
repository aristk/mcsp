/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockLift
import SuperlinearMcsp.XorMessages
import SuperlinearMcsp.PrivateFactors
import SuperlinearMcsp.PrepareBlocks

/-!
# Compiling the local choices and all outgoing messages

Each bit to send costs one equality and one conjunction. The receiving
copies are live inputs. The bound includes all private assignments and
all appearances of the external bits.
-/

noncomputable section

namespace SuperlinearMcsp.XorNetwork

open FactorNet ParityCost Router
open Research.B2 Research.WireBuild Wires
open scoped Classical

variable {X M U : Type} {ℓ a b c m : ℕ} [Fintype M] {P : Ports U}

theorem bus_eq : Checks ((lines M).pair (lines M)) (fun v ↦ v.1 = v.2)
    (Fintype.card M*2) := by
  have hc (i : M) : Checks ((lines M).pair (lines M)) (fun v ↦ v.1 i = v.2 i) 1 := by
    intro n A x hx
    convert gate (ready (hx.1 i)) (ready (hx.2 i)) (· == ·) using 1
    funext j
    exact Bool.eq_iff_iff.mpr (by simp)
  have he := Checks.all (F := fun (i : M) (v : Bus M × Bus M) ↦ v.1 i = v.2 i) hc
  exact he.congr (fun _ ↦ funext_iff.symm)

abbrev full (X M : Type) (P : Ports U) := (lines (Interface X M)).pair P

variable {send : Bus X → U → Bus M} {test : Bus X → U → Bus M → ZMod 2}

theorem sending (h : Prepares ((lines X).pair P) (lines M) (fun u ↦ send u.1 u.2) a) :
    Checks (full X M P) (fun z ↦ sent z.1 = send (data z.1) z.2)
      (a+Fintype.card M*2) := by
  have hf : Prepares (full X M P) ((lines X).pair P) (fun z ↦ (data z.1,z.2)) 0 :=
    Prepares.free (fun hx ↦ ⟨fun i ↦ hx.1 (.inl i),hx.2⟩)
  have ho : Prepares (full X M P) (lines M) (fun z ↦ sent z.1) 0 :=
    Prepares.free (fun hx i ↦ hx.1 (.inr (.inl i)))
  have ht := bus_eq.pre (ho.both (h.prior hf))
  rw [zero_add] at ht
  exact ht

variable [Fintype U]

def perBlock (M : Type) [Fintype M] (a b c : ℕ) := 3*b+(a+Fintype.card M*2+c+1)+1

theorem cost (hb : Compact P b)
    (hs : Prepares ((lines X).pair P) (lines M) (fun u ↦ send u.1 u.2) a)
    (ht : Computes (((lines X).pair P).pair (lines M))
      (fun z ↦ test z.1.1 z.1.2 z.2) c) :
    Computes (lines (Interface X M)) (block send test) (perBlock M a b c) := by
  have hr : Prepares (full X M P) (((lines X).pair P).pair (lines M))
      (fun z ↦ ((data z.1,z.2),seen z.1)) 0 :=
    Prepares.free fun hx ↦ ⟨⟨fun i ↦ hx.1 (.inl i),hx.2⟩,fun i ↦ hx.1 (.inr (.inr i))⟩
  have hm := ht.pre hr
  rw [zero_add] at hm
  let f (z : Bus (Interface X M)) (u : U) :=
    if sent z = send (data z) u then test (data z) u (seen z) else 0
  apply Computes.sum_compact (f := f) hb
  apply ((sending hs).computes.mul hm).congr
  intro z
  by_cases he : sent z.1 = send (data z.1) z.2 <;> simp [he,f]

theorem realize [Fintype X] (d : M → Word ℓ) (hb : Compact P b)
    (hs : Prepares ((lines X).pair P) (lines M) (fun u ↦ send u.1 u.2) a)
    (ht : Computes (((lines X).pair P).pair (lines M))
      (fun z ↦ test z.1.1 z.1.2 z.2) c)
    (room : Fintype.card X + 2*Fintype.card M + 4*perBlock M a b c + 2 ≤ m) :
    ∃ B : Net (Interface X M) (ZMod 2), B.order = m ∧ B.width ≤ 5*perBlock M a b c+2 ∧
      (lift d B).order = 2^ℓ * m ∧ (lift d B).eval = distributed d send test := by
  obtain ⟨B,h₁,h₂,h₃,_,h₄⟩ := compile d (cost (test := test) (send := send) hb hs ht) room
  exact ⟨B,h₁,h₂,h₃,h₄.trans (funext (contract_eq d send test))⟩

end SuperlinearMcsp.XorNetwork
