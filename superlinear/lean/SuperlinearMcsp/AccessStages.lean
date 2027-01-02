/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AccessWires
import SuperlinearMcsp.PrepareBlocks

/-!
# The gate budget of the three RAM sorting stages

Within a transfer the input, output and both address maps are already
live. Between stages the projections use the XOR masks of the middle
and last runs. The budget counts every routing invocation separately.
-/

noncomputable section

namespace SuperlinearMcsp.AccessSlices

open AccessKeys Router AccessPins Padding ParityCost ThreeStage
open Research.B2 Research.LookupBank Wires
open scoped Classical

variable {b n ℓ H s t cap : ℕ} {A : Set (Table n)} {U : Type}

abbrev Words (ℓ s b : ℕ) := Word ℓ → Row (s+s) (Key b)
abbrev Output (ℓ s t b : ℕ) := Input ℓ s (Key b) × Witness ℓ s t (Key b)
abbrev Frame (ℓ s t b : ℕ) := Input ℓ s (Key b) × Output ℓ s t b
abbrev logsIn (ℓ s b : ℕ) := (key b).family (Fin (2^ℓ*s))
abbrev logsOut (ℓ s t H b : ℕ) := (logsIn ℓ s b).pair (witness ℓ s t H b)
abbrev framePins (ℓ s t H b : ℕ) := (logsIn ℓ s b).pair (logsOut ℓ s t H b)

def outBudget (ℓ s t H b : ℕ) :=
  (2^ℓ*s)*(4*b+3+1) + witnessCost ℓ s t H b + 1

theorem out_compact (hm : s+s = 2^H) :
    Compact (logsOut ℓ s t H b) (outBudget ℓ s t H b) :=
  ((compact_key b).array _).pair (compact_witness _ _ _ _ _ hm)

theorem padded_at {x : Bits n → Fin s → Key b} (hc : Constants A)
    (hx : ((key b).family (Fin s)).live A x) (j : Fin (s+s)) :
    (padded b).live A (fun v ↦ pad (x v) j) := by
  unfold pad
  simp only [Function.comp_apply]
  cases finSumFinEquiv.symm j with
  | inl i => exact ⟨hc false,hx i⟩
  | inr i => exact ⟨hc true,fixed_word hc (nilKey b).1,fixed_word hc (nilKey b).2.1,
      fixed_word hc (nilKey b).2.2.1,fixed_word hc (nilKey b).2.2.2⟩

abbrev rowPins (s b : ℕ) := (padded b).family (Fin (s+s))

theorem input_at {x : Bits n → Input ℓ s (Key b)} (hc : Constants A)
    (hx : (logsIn ℓ s b).live A x) (i : Word ℓ) :
    (rowPins s b).live A (fun v ↦ block (x v ∘ finProdFinEquiv) i) :=
  padded_at (x := fun v j ↦ x v (finProdFinEquiv (i,j))) hc (fun j ↦ hx (finProdFinEquiv (i,j)))

theorem local_at {x : Bits n → Data ℓ s (Key b)} (hc : Constants A)
    (hx : (localRows ℓ s b).live A x) (i : Word ℓ) :
    (rowPins s b).live A (fun v ↦ block (x v) i) :=
  padded_at (x := fun v j ↦ x v (i,j)) hc (fun j ↦ hx (i,j))

theorem middle_at {x : Bits n → Data ℓ s (Key b)} (hc : Constants A)
    (hx : (localRows ℓ s b).live A x) (i : Word ℓ) :
    (rowPins s b).live A (fun v ↦ block (x v ∘ (middle ℓ s).symm) i) :=
  padded_at (x := fun v j ↦ x v ((middle ℓ s).symm (i,j))) hc
    (fun j ↦ hx ((middle ℓ s).symm (i,j)))

theorem midData_at (e : Slots ℓ s t) {x : Bits n → Runs ℓ t (Key b)}
    (hx : (allRows ℓ t b).live A x) (i : Word ℓ) :
    (rowPins s b).live A (fun v ↦ flat e (x v) i) :=
  fun j ↦ hx i (e.symm j).1 (e.symm j).2

theorem lastData_at (e : Slots ℓ s t) {x : Bits n → Runs ℓ t (Key b)}
    (hx : (allRows ℓ t b).live A x) (i : Word ℓ) :
    (rowPins s b).live A (fun v ↦ flat e (jump (x v)) i) :=
  fun j ↦ hx (ShiftLeg.xor i (e.symm j).1) (e.symm j).1 (e.symm j).2

def stageCost (ℓ cap : ℕ) := 2^ℓ*(65*(cap+1)+1)

theorem layer (q : TwoScales.Test H cap) (hm : s+s = 2^H) {P : Ports U}
    (x y : U → Words ℓ s b) (m : U → Word ℓ → Maps (s+s))
    (h : ∀ i, Prepares P (signals (s+s) H b) (fun u ↦ (m u i,x u i,y u i)) 0) :
    Computes P (fun u ↦ move 16 (TestField.trace q.circuit) hm (x u) (y u) (m u))
      (stageCost ℓ cap) := by
  let f (i : Word ℓ) (u : U) := ∏ j : Lane 16, ∑ z, TestField.trace q.circuit
    (request hm (x u i) (y u i) (m u i) j) z
  have hh (i : Word ℓ) : Computes P (f i) (65*(cap+1)) := by
    have hu := (block_cost (b := b) q hm).pre (h i)
    rw [zero_add] at hu
    exact hu
  have ha := Computes.all (F := f) hh
  rw [Fintype.card_fin] at ha
  exact ha

variable (q : TwoScales.Test H cap) (hm : s+s = 2^H) (e : Slots ℓ s t)

theorem transfers :
    Computes (framePins ℓ s t H b) (fun z ↦
      move 16 (TestField.trace q.circuit) hm (block (z.1 ∘ finProdFinEquiv))
        (block z.2.2.localRows) z.2.2.firstMaps *
      move 16 (TestField.trace q.circuit) hm (block (z.2.2.localRows ∘ (middle ℓ s).symm))
        (flat e z.2.2.log.rows) z.2.2.log.mid *
      move 16 (TestField.trace q.circuit) hm (flat e (jump z.2.2.log.rows))
        (block (z.2.1 ∘ finProdFinEquiv)) z.2.2.log.last)
      (stageCost ℓ cap + stageCost ℓ cap + 1 + stageCost ℓ cap + 1) := by
  have ha := layer q hm (P := framePins ℓ s t H b)
    (fun z ↦ block (z.1 ∘ finProdFinEquiv)) (fun z ↦ block z.2.2.localRows)
    (fun z ↦ z.2.2.firstMaps) (fun i ↦ Prepares.fixed fun hc hx ↦
      ⟨hx.2.2.2.1 i,input_at hc hx.1 i,local_at hc hx.2.2.1 i⟩)
  have hc := layer q hm (P := framePins ℓ s t H b)
    (fun z ↦ block (z.2.2.localRows ∘ (middle ℓ s).symm))
    (fun z ↦ flat e z.2.2.log.rows) (fun z ↦ z.2.2.log.mid)
    (fun i ↦ Prepares.fixed fun hc hx ↦
      ⟨hx.2.2.2.2.2.1 i,middle_at hc hx.2.2.1 i,midData_at e hx.2.2.2.2.1 i⟩)
  have hd := layer q hm (P := framePins ℓ s t H b)
    (fun z ↦ flat e (jump z.2.2.log.rows)) (fun z ↦ block (z.2.1 ∘ finProdFinEquiv))
    (fun z ↦ z.2.2.log.last) (fun i ↦ Prepares.fixed fun hc hx ↦
      ⟨hx.2.2.2.2.2.2 i,lastData_at e hx.2.2.2.2.1 i,input_at hc hx.2.1 i⟩)
  exact (ha.mul hc).mul hd

end SuperlinearMcsp.AccessSlices
