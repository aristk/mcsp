/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.MemoryLink
import SuperlinearMcsp.AccessProof

/-!
# Distributing one three-stage sorting certificate over identical blocks

The local guesses contain neither incoming messages nor a copy of the
other blocks' address maps. Reindexing these guesses is a bijection.
-/

noncomputable section

namespace SuperlinearMcsp.SortBlock

open Router AccessKeys AccessPins ThreeStage Padding ParityCost
open scoped Classical

variable {ℓ s t b H : ℕ}

abbrev Keys (s b : ℕ) := Fin s → Key b
abbrev Stream (ℓ t b : ℕ) := Word ℓ → Row t (Key b)
abbrev Relay (ℓ s t b : ℕ) := Keys s b × (Fin t → Word ℓ → WithTop (Key b))

set_option synthInstance.maxSize 1024

structure Piece (ℓ s t b : ℕ) where
  out : Keys s b
  first : Keys s b
  front : Maps (s+s)
  stream : Stream ℓ t b
  mid : Maps (s+s)
  back : Maps (s+s)
  deriving Fintype

abbrev keyPins (s b : ℕ) := (key b).family (Fin s)
abbrev runPins (ℓ t b : ℕ) := ((padded b).family (Fin t)).family (Word ℓ)
abbrev relayPins (ℓ s t b : ℕ) :=
  (keyPins s b).pair (((padded b).family (Word ℓ)).family (Fin t))

def pins (ℓ s t H b : ℕ) : Ports (Piece ℓ s t b) where
  live A x :=
    (keyPins s b).live A (Piece.out ∘ x) ∧ (keyPins s b).live A (Piece.first ∘ x) ∧
    (SortPins.maps (s+s) H).live A (Piece.front ∘ x) ∧
    (runPins ℓ t b).live A (Piece.stream ∘ x) ∧
    (SortPins.maps (s+s) H).live A (Piece.mid ∘ x) ∧
    (SortPins.maps (s+s) H).live A (Piece.back ∘ x)
  more hx hu :=
    ⟨(keyPins s b).more hx.1 hu,(keyPins s b).more hx.2.1 hu,
     (SortPins.maps _ H).more hx.2.2.1 hu,(runPins ℓ t b).more hx.2.2.2.1 hu,
     (SortPins.maps _ H).more hx.2.2.2.2.1 hu,(SortPins.maps _ H).more hx.2.2.2.2.2 hu⟩

def pack : (Keys s b × Keys s b × Maps (s+s) × Stream ℓ t b × Maps (s+s) × Maps (s+s)) ≃
    Piece ℓ s t b where
  toFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2⟩
  invFun x := (x.out,x.first,x.front,x.stream,x.mid,x.back)
  left_inv _ := rfl
  right_inv _ := rfl

def cost (ℓ s t H b : ℕ) :=
  2*(s*(4*b+4)) + 3*mapCost s H + 2^ℓ*(t*(3*(4*b+3)+2)+1) + 5

theorem compact (hm : s+s = 2^H) : Compact (pins ℓ s t H b) (cost ℓ s t H b) := by
  have hk := (compact_key b).array s
  have hm' := SortPins.compact_maps hm
  have hr := ((compact_padded b).array t).array (2^ℓ)
  have he := hk.pair (hk.pair (hm'.pair (hr.pair (hm'.pair hm'))))
  exact (he.rewire (Q := pins ℓ s t H b) pack (fun hx ↦ hx)).mono (by
    unfold cost mapCost
    exact le_of_eq (by ring))

def spread : AccessSlices.Output ℓ s t b ≃ (Word ℓ → Piece ℓ s t b) where
  toFun z i := ⟨ScheduledRam.rowOf z.1 i, fun j ↦ z.2.localRows (i,j),
    z.2.firstMaps i, z.2.log.rows i, z.2.log.mid i,z.2.log.last i⟩
  invFun z := (fun j ↦ (z (finProdFinEquiv.symm j).1).out (finProdFinEquiv.symm j).2,
    ⟨fun p ↦ (z p.1).first p.2, fun i ↦ (z i).front,
      ⟨fun i ↦ (z i).stream,fun i ↦ (z i).mid,fun i ↦ (z i).back⟩⟩)
  left_inv u := by
    refine Prod.ext (funext fun j ↦ ?_) rfl
    simp only [ScheduledRam.rowOf,Prod.mk.eta,Equiv.apply_symm_apply]
  right_inv z := by
    funext i
    have hu : ScheduledRam.rowOf (fun j : Fin (Length ℓ s) ↦
        (z (finProdFinEquiv.symm j).1).out (finProdFinEquiv.symm j).2) i =
        (z i).out := by
      funext j
      simp only [ScheduledRam.rowOf, Equiv.symm_apply_apply]
    simp only [hu]

def send (z : Piece ℓ s t b) : Relay ℓ s t b := (z.first,fun j d ↦ z.stream d j)

def deliver : XorNetwork.Exchange ℓ (Relay ℓ s t b) :=
  XorNetwork.joinRows (XorNetwork.shiftRows (ThreeStage.mask ℓ))
    (XorNetwork.parallelRows (XorNetwork.shiftRows id))

def merge (e : Slots ℓ s t) (z : Stream ℓ t b) : Row (s+s) (Key b) :=
  fun j ↦ z (e.symm j).1 (e.symm j).2

def Valid (e : Slots ℓ s t) (u : Keys s b) (z : Piece ℓ s t b) (m : Relay ℓ s t b) :=
  Stable.Transfer z.front.a z.front.p (pad u) (pad z.first) ∧
  Stable.Transfer z.mid.a z.mid.p (pad m.1) (merge e z.stream) ∧
  Stable.Transfer z.back.a z.back.p (merge e (fun d j ↦ m.2 j d)) (pad z.out) ∧
  Blanks (pad z.first) z.front.p ∧ increasing z.first ∧
  Blanks (merge e z.stream) z.mid.p ∧ (∀ d, nondecreasing (z.stream d)) ∧
  Blanks (pad z.out) z.back.p

theorem distributed (e : Slots ℓ s t) (u v : Input ℓ s (Key b)) (w : Witness ℓ s t (Key b)) :
    ((∀ i, Valid e (ScheduledRam.rowOf u i) (spread (v,w) i)
      (deliver (send ∘ spread (v,w)) i)) ∧ increasing v) ↔ ThreeStage.Checks e u v w := by
  rw [checks_iff]
  simp only [Valid,forall_and,stageReady,stageScans,and_assoc]
  rfl

end SuperlinearMcsp.SortBlock
