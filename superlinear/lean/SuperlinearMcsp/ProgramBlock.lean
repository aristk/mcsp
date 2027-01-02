/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockService
import SuperlinearMcsp.OriginWires

/-!
# A block with a uniform instruction circuit and a live index

The instruction interface has no dependence on the block or timestamp.
The circuit uses the index to produce all timestamps, input addresses
and padding addresses, including when a stride is not a power of two.
-/

noncomputable section

namespace SuperlinearMcsp.TickCost

open Execution ChoiceTape BoundedRam AccessKeys AccessPins ParityCost
open ScheduledRam Initialization Memory Router

variable {σ : Type} {a s k n q c ℓ u v H : ℕ} {P : Ports (State σ)} {p : Code σ}

/-- All fields except the timestamp, together with the outgoing state. -/
def InstructionCost (P : Ports (State σ)) (p : Code σ) (a c : ℕ) :=
  Prepares (P.pair (draw a)) (P.pair (key (a+1))) (fun z ↦ step p 0 z.1 z.2) c

theorem clocked (ht : InstructionCost P p a c) (h : Addition (a+1) k) (t q : ℕ) :
    One (digits ℓ) P p (fun i ↦ t+i.val*q) a (ℓ*k+c) := by
  let T := (digits ℓ).pair (P.pair (draw a))
  have hr : Prepares T (digits ℓ) Prod.fst 0 := Prepares.free (fun hx ↦ hx.1)
  have he : Prepares T (P.pair (draw a)) Prod.snd 0 := Prepares.free (fun hx ↦ hx.2)
  have hc := (origin h t q).prior hr
  intro N A j x hx hA
  obtain ⟨B,hAB,hB,hu⟩ := (hc.both (Prepares.prior ht he)) x hx hA
  exact ⟨B,hAB,hB,hu.2.1,hu.2.2.1,hu.1,hu.2.2.2.2⟩

def blockCost (ℓ n q v c k : ℕ) := (ℓ*k+n*k)+q*(ℓ*k+c)+(ℓ*k+v*k)

theorem program (ht : InstructionCost P p a c) (h : Addition (a+1) k)
    (hs : n+q+v = s) :
    Prepares ((digits ℓ).pair (line P a n q)) (P.pair (entries a s))
      (fun z ↦ service p z.1 z.2 hs) (blockCost ℓ n q v c k) := by
  have hi := interval_cost (ℓ := ℓ) h 0 n
  simp only [zero_add] at hi
  refine service_cost (c := ℓ*k+c) ?_ hi (interval_cost h (2^a+1) v) hs
  intro j _
  have he : (fun i : Word ℓ ↦ 1+i.val*q+j) = (fun i ↦ 1+j+i.val*q) := by
    funext i; omega
  rw [he]
  exact clocked ht h _ _

def complexity (ℓ H c k : ℕ) := blockCost ℓ (given H) (ticks H) (extra H) c k

theorem linear (hh : 4 ≤ H) :
    complexity ℓ H c k ≤ 2^H * (c+(ℓ+1)*k) + 2*(ℓ*k) := by
  have hs : given H+ticks H+extra H ≤ 2^H := (sizes hh).trans_le (Nat.div_le_self _ _)
  have ht := Nat.mul_le_mul_right (c+(ℓ+1)*k) hs
  have h₀ : 0 ≤ given H*c + extra H*c + given H*(ℓ*k) + extra H*(ℓ*k) + ticks H*k :=
    Nat.zero_le _
  unfold complexity blockCost
  refine le_trans ?_ (Nat.add_le_add_right ht _)
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul] at *
  omega

theorem prepared (ht : InstructionCost P p a c) (h : Addition (a+1) k)
    (hh : 4 ≤ H) :
    Prepares ((digits ℓ).pair (line P a (given H) (ticks H)))
      (P.pair (entries a (blockSize H)))
      (fun z ↦ service p z.1 z.2 (sizes hh))
      (2^H * (c+(ℓ+1)*k) + 2*(ℓ*k)) :=
  (program ht h (sizes hh)).mono (linear hh)

end SuperlinearMcsp.TickCost
