/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.SortBlockCost
import SuperlinearMcsp.ControlCost

/-!
# One local factor for the distributed RAM trace

Each factor checks three word transfers, the sorted log around its
own block and one control transition. The parity cost of a transfer
already includes its private bits.
-/

noncomputable section

namespace SuperlinearMcsp.LocalVerifier

open Router Execution AccessKeys MemoryLink SortBlock ScheduledRam Initialization
open ThreeStage (Slots Input Witness increasing)
open ParityCost
open scoped Classical

variable {σ : Type} {ℓ s t b H cap k a c : ℕ}

abbrev Replay (ℓ s b : ℕ) := Word ℓ → Keys s b → (Fin ℓ → Key b) → Prop

def terminal (hs : 0 < s) : Fin s := ⟨s-1, by omega⟩

def Exact (r : Replay ℓ s b) (hs : 0 < s) :=
  ∀ v : Input ℓ s (Key b), (∀ i, r i (rowOf v i)
    (fun d ↦ rowOf v (ShiftLeg.xor i (BoundaryMasks.boundary d)) (terminal hs))) ↔
      increasing v ∧ Memory.adjacent zeros zeros (rows v)

abbrev Carry (σ : Type) (ℓ s t b : ℕ) := Messages (State σ) ℓ s t b
abbrev Node (σ : Type) (ℓ s t b : ℕ) :=
  Word ℓ × Bool × State σ × State σ × Keys s b × Piece ℓ s t b

variable (q : State σ) (e : Slots ℓ s t) (r : Replay ℓ s b) (hs : 0 < s)

def publish (hs : 0 < s) (v : Node σ ℓ s t b) : Carry σ ℓ s t b :=
  let z := v.2.2.2.2.2
  MemoryLink.pack v.2.2.2.1 (z.out (terminal hs)) z.first z.stream

def good (v : Node σ ℓ s t b) (z : Carry σ ℓ s t b) :=
  BlockControl.valid q v.1 v.2.1 v.2.2.1 v.2.2.2.1 z.1 ∧
  SortBlock.Valid e v.2.2.2.2.1 v.2.2.2.2.2 z.2.2 ∧
  r v.1 v.2.2.2.2.2.out z.2.1

def scatter (f : Word ℓ → Bool) (x y : Word ℓ → State σ) (u v : Input ℓ s (Key b))
    (w : Witness ℓ s t (Key b)) (i : Word ℓ) : Node σ ℓ s t b :=
  (i,f i,x i,y i,rowOf u i,spread (v,w) i)

theorem distributed (he : Exact r hs) (f : Word ℓ → Bool) (x y : Word ℓ → State σ)
    (u v : Input ℓ s (Key b)) (w : Witness ℓ s t (Key b)) :
    let N := scatter f x y u v w
    (∀ i, good q e r (N i) (exchange (publish hs ∘ N) i)) ↔
      (BlockControl.sparse f ∧ BlockControl.linked (BlockControl.branch q (f 0)) x y ∧
       accepting (y (BlockControl.last ℓ)) = true) ∧ verified e u v w := by
  dsimp only
  simp only [good,forall_and]
  refine and_congr (BlockControl.distributed q f x y) ?_
  have h := SortBlock.distributed e u v w
  refine Iff.trans (and_congr Iff.rfl (he v)) ?_
  exact (and_assoc.symm.trans (and_congr h Iff.rfl))

abbrev replayPins (ℓ s b : ℕ) :=
  (TickCost.digits ℓ).pair ((keyPins s b).pair (keyPins ℓ b))

def ReplayCost (r : Replay ℓ s b) (c : ℕ) :=
  Checks (replayPins ℓ s b) (fun z ↦ r z.1 z.2.1 z.2.2) c

abbrev ports (P : Ports (State σ)) (ℓ s t H b : ℕ) :=
  (TickCost.digits ℓ).pair (SlotBits.boolean.pair (P.pair (P.pair
    ((keyPins s b).pair (SortBlock.pins ℓ s t H b)))))

theorem sending (P : Ports (State σ)) (ℓ t H b : ℕ) (hs : 0 < s) :
    Prepares (ports P ℓ s t H b) (MemoryLink.pins P ℓ s t b) (publish hs) 0 :=
  Prepares.free (fun hx ↦ ⟨fun _ ↦ hx.2.2.2.1,fun _ ↦ hx.2.2.2.2.2.1 (terminal hs),
    hx.2.2.2.2.2.2.1,fun j d ↦ hx.2.2.2.2.2.2.2.2.1 d j⟩)

def cost (ℓ s t H b k c cap : ℕ) :=
  BlockControl.cost ℓ k + (SortBlock.price ℓ s t H b cap + c + 1) + 1

theorem test {P : Ports (State σ)} (hP : Codec P k a) (hc : ReplayCost r c)
    (t₀ : TwoScales.Test H cap) (hm : s+s = 2^H) (hp : 0 < H) (hw : b ≤ 16*H) :
    Tests ((ports P ℓ s t H b).pair (MemoryLink.pins P ℓ s t b))
      (fun z ↦ good q e r z.1 z.2) (cost ℓ s t H b k c cap) := by
  let T := (ports P ℓ s t H b).pair (MemoryLink.pins P ℓ s t b)
  have ht : Prepares T (BlockControl.wiresIn P ℓ)
      (fun z ↦ (z.1.1,z.1.2.1,z.1.2.2.1,z.1.2.2.2.1,z.2.1)) 0 :=
    Prepares.free fun hx ↦ ⟨hx.1.1,hx.1.2.1,hx.1.2.2.1,hx.1.2.2.2.1,hx.2.1⟩
  have hh : Prepares T (SortBlock.frame ℓ s t H b)
      (fun z ↦ (z.1.2.2.2.2.1,z.1.2.2.2.2.2,z.2.2.2)) 0 :=
    Prepares.free fun hx ↦ ⟨hx.1.2.2.2.2.1,hx.1.2.2.2.2.2,hx.2.2.2⟩
  have hj : Prepares T (replayPins ℓ s b)
      (fun z ↦ (z.1.1,z.1.2.2.2.2.2.out,z.2.2.1)) 0 :=
    Prepares.free fun hx ↦ ⟨hx.1.1,hx.1.2.2.2.2.2.1,hx.2.2.1⟩
  exact ((BlockControl.test hP q).free ht).test.and
    (((SortBlock.test e hm t₀ hp hw).free hh).and (Checks.free hc hj).test)

end SuperlinearMcsp.LocalVerifier
