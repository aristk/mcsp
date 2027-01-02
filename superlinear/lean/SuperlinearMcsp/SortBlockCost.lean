/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ParityIndicator
import SuperlinearMcsp.SortBlock

/-! # The gate bound for checking one block of the sorting certificate. -/

noncomputable section

namespace SuperlinearMcsp.SortBlock

open Router AccessKeys AccessPins Padding ParityCost
open ThreeStage (Slots increasing nondecreasing)
open scoped Classical

variable {ℓ s t b H cap : ℕ}

abbrev Instance (ℓ s t b : ℕ) := Keys s b × Piece ℓ s t b × Relay ℓ s t b
abbrev frame (ℓ s t H b : ℕ) :=
  (keyPins s b).pair ((pins ℓ s t H b).pair (relayPins ℓ s t b))

variable (e : Slots ℓ s t) (hm : s+s = 2^H)

def guard (e : Slots ℓ s t) (z : Piece ℓ s t b) :=
  Blanks (pad z.first) z.front.p ∧ increasing z.first ∧
  Blanks (merge e z.stream) z.mid.p ∧ (∀ d, nondecreasing (z.stream d)) ∧
  Blanks (pad z.out) z.back.p

def scans (ℓ s t H b : ℕ) :=
  3*((s+s)*(8*H+4)) + s*(16*b+1) + 2^ℓ*(t*(16*b+3)+1) + 4

include hm in
theorem guard_cost (b : ℕ) :
    Checks (pins ℓ s t H b) (guard e) (scans ℓ s t H b) := by
  let P := pins ℓ s t H b
  let T := (rowFamily s b).pair (SortPins.maps (s+s) H)
  have ho : Checks T (fun x ↦ Blanks x.1 x.2.p) ((s+s)*(8*H+4)) := AccessSlices.orders b hm
  have ha : Prepares P T (fun z ↦ (pad z.first,z.front)) 0 :=
    Prepares.fixed fun hc hx ↦ ⟨AccessSlices.padded_at hc hx.2.1,hx.2.2.1⟩
  have hb : Prepares P (keyPins s b) Piece.first 0 := Prepares.free (fun hx ↦ hx.2.1)
  have hd : Prepares P T (fun z ↦ (merge e z.stream,z.mid)) 0 :=
    Prepares.free fun hx ↦ ⟨fun j ↦ hx.2.2.2.1 (e.symm j).1 (e.symm j).2,hx.2.2.2.2.1⟩
  have hx (d : Word ℓ) : Prepares P ((padded b).family (Fin t)) (fun z ↦ z.stream d) 0 :=
    Prepares.free fun hy ↦ hy.2.2.2.1 d
  have hr (d : Word ℓ) : Checks P (fun z ↦ nondecreasing (z.stream d)) (t*(16*b+3)) :=
    (Checks.neighbors ((key_le b).marked_le (nilKey b)) t).free (hx d)
  have hi := Checks.all hr
  rw [Fintype.card_fin] at hi
  have hf : Prepares P T (fun z ↦ (pad z.out,z.back)) 0 :=
    Prepares.fixed fun hc hy ↦ ⟨AccessSlices.padded_at hc hy.1,hy.2.2.2.2.2⟩
  have hlt := (Checks.neighbors (key_lt b) s).free hb
  exact ((ho.free ha).and (hlt.and ((ho.free hd).and (hi.and (ho.free hf))))).mono (by
    unfold scans
    omega)

def price (ℓ s t H b cap : ℕ) := 195*(cap+1) + scans ℓ s t H b + 3

include hm in
theorem test (q : TwoScales.Test H cap) (hp : 0 < H) (hw : b ≤ 16*H) :
    Tests (frame ℓ s t H b) (fun u ↦ Valid e u.1 u.2.1 u.2.2) (price ℓ s t H b cap) := by
  let P := frame ℓ s t H b
  let R := AccessSlices.signals (s+s) H b
  have h₁ : Prepares P R (fun z ↦ (z.2.1.front,pad z.1,pad z.2.1.first)) 0 :=
    Prepares.fixed fun hc hx ↦ ⟨hx.2.1.2.2.1,AccessSlices.padded_at hc hx.1,
      AccessSlices.padded_at hc hx.2.1.2.1⟩
  have h₂ : Prepares P R (fun z ↦ (z.2.1.mid,pad z.2.2.1,merge e z.2.1.stream)) 0 :=
    Prepares.fixed fun hc hx ↦ ⟨hx.2.1.2.2.2.2.1,AccessSlices.padded_at hc hx.2.2.1,
      fun j ↦ hx.2.1.2.2.2.1 (e.symm j).1 (e.symm j).2⟩
  have h₃ : Prepares P R (fun z ↦ (z.2.1.back,merge e (fun d j ↦ z.2.2.2 j d),pad z.2.1.out)) 0 :=
    Prepares.fixed fun hc hx ↦ ⟨hx.2.1.2.2.2.2.2,
      fun j ↦ hx.2.2.2 (e.symm j).2 (e.symm j).1,AccessSlices.padded_at hc hx.2.1.1⟩
  have hr : Prepares P (pins ℓ s t H b) (fun z ↦ z.2.1) 0 := Prepares.free fun hx ↦ hx.2.1
  have hu := ((guard_cost e hm b).free hr).test
  have ha := Tests.route q hm hp hw
  exact ((ha.free h₁).and ((ha.free h₂).and ((ha.free h₃).and hu))).mono (by
    unfold price
    omega)

end SuperlinearMcsp.SortBlock
