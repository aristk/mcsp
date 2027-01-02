/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.MessageLink

/-! # The value and number of vertices of a repeated block with typed messages. -/

noncomputable section

namespace SuperlinearMcsp.XorNetwork

open ParityCost Router FactorNet
open scoped Classical

variable {X U V : Type} {ℓ k a b c r m : ℕ} {P : Ports U} {Q : Ports V}
  {f : Exchange ℓ V} (L : Link Q f k r)
  (send : Bus X → U → V) (test : Bus X → U → V → ZMod 2)

def publish (x : Bus X) (u : U) := L.encode (send x u)

def consume (x : Bus X) (u : U) (v : Bus L.M) := test x u (L.decode v)

theorem publish_cost
    (hs : Prepares ((lines X).pair P) Q (fun u ↦ send u.1 u.2) a) :
    Prepares ((lines X).pair P) (lines L.M) (fun u ↦ publish L send u.1 u.2) a :=
  hs.after (Prepares.free (fun hx ↦ L.wired hx))

theorem consume_cost
    (ht : Computes (((lines X).pair P).pair Q) (fun z ↦ test z.1.1 z.1.2 z.2) c) :
    Computes (((lines X).pair P).pair (lines L.M))
      (fun z ↦ consume L test z.1.1 z.1.2 z.2) (r+c) :=
  ht.pre (L.read.lift _)

variable [Fintype U]

def aggregate (f : Exchange ℓ V) (x : Word ℓ → Bus X) :=
  ∑ z : Word ℓ → U, ∏ i : Word ℓ, test (x i) (z i)
    (f (fun j ↦ send (x j) (z j)) i)

theorem typed (x : Word ℓ → Bus X) :
    distributed L.mask (publish L send) (consume L test) (Function.uncurry x) =
      aggregate send test f x := by
  apply Fintype.sum_congr
  intro u
  apply Fintype.prod_congr
  intro i
  exact congrArg (test (x i) (u i)) (L.correct (fun j ↦ send (x j) (u j)) i)

def volume (primary k a b c r : ℕ) :=
  primary + 2*k + 4*(3*b+(a+k*2+(r+c)+1)+1) + 2

def Realized (ℓ m k : ℕ) (g : (Word ℓ → Bus X) → ZMod 2) [Fintype X] :=
  ∃ (M : Type) (_ : Fintype M) (d : M → Word ℓ) (B : Net (Interface X M) (ZMod 2)),
    Fintype.card M = k ∧ B.order = m ∧ (lift d B).order = 2^ℓ*m ∧
      ∀ x, (lift d B).eval (Function.uncurry x) = g x

include L in
theorem realize_typed [Fintype X] (hb : Compact P b)
    (hs : Prepares ((lines X).pair P) Q (fun u ↦ send u.1 u.2) a)
    (ht : Computes (((lines X).pair P).pair Q) (fun z ↦ test z.1.1 z.1.2 z.2) c)
    (room : volume (Fintype.card X) k a b c r ≤ m) :
    Realized ℓ m k (aggregate send test f) := by
  have hc : Fintype.card X + 2*Fintype.card L.M +
      4*perBlock L.M a b (r+c) + 2 ≤ m := by
    unfold perBlock
    rw [L.size]
    exact room
  obtain ⟨B,h₁,_,h₂,h₃⟩ := realize (send := publish L send) (test := consume L test)
    L.mask hb (publish_cost L send hs) (consume_cost L test ht) hc
  refine ⟨L.M,L.finite,L.mask,B,L.size,h₁,h₂,?_⟩
  intro x
  rw [h₃,typed]

end SuperlinearMcsp.XorNetwork
