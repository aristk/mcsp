/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortFields
import SuperlinearMcsp.LocalCosts

/-!
# Rewiring a decoded sorting record to all nine batch calls

The two long banks of triples consist of two input fields and one
constant index per record. Prefixes and XOR shifts change which wire
is selected, so no additional gates are charged for them here.
-/

noncomputable section

namespace SuperlinearMcsp.SortPins

open ParityCost ThreeStage Router Padding Transfer RoutingValue
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {h w n ℓ s t H : ℕ} {A : Set (Table n)}

set_option exponentiation.threshold 300

def request (ℓ s H : ℕ) : Ports (Long ℓ s) where
  live A x := ∀ j, (triples (Length ℓ s) H).live A (fun b ↦ before (x b) j) ∧
    (triples (Length ℓ s) H).live A (fun b ↦ after (x b) j)
  more hx hs := fun j ↦ ⟨(triples _ _).more (hx j).1 hs,(triples _ _).more (hx j).2 hs⟩

abbrev inputs (t h : ℕ) (hn : Length ℓ s = 2^H) :=
  (request ℓ s H).pair (witness t h hn)

theorem primary (hh : 256 ≤ h) :
    Prepares (RouterPins.ports (wordBits h))
      (request (indexBits h) (halfBlock h) (wordBits h)) (asRequest hh) 0 := by
  apply Prepares.fixed
  intro n A x hc hx i
  let j := (toLength hh).symm i
  have ha := (live_bits (x := fun b ↦ (x b).a j) (A := A)).mpr (hx.a j)
  have hp := (live_bits (x := fun b ↦ (x b).p j) (A := A)).mpr (hx.p j)
  have h₁ := (live_bits (x := fun b ↦ (x b).x j) (A := A)).mpr (hx.x j)
  have h₂ := (live_bits (x := fun b ↦ (x b).y j) (A := A)).mpr (hx.y j)
  have hi := fixed_word (h := wordBits h) hc i
  exact ⟨⟨live_congr (size_eq hh).symm ha,hi,live_congr (size_eq hh).symm h₁⟩,
    hi,live_congr (size_eq hh).symm hp,live_congr (size_eq hh).symm h₂⟩

variable {hh : 256 ≤ h} {hw : 2^267*h ≤ w}

theorem connect {x y : Bits n → SortGate.WordRows (indexBits h) (halfBlock h)}
    {m : Bits n → SortGate.WireMaps (indexBits h) (halfBlock h)}
    (hc : Constants A) (hx : (rows (size_eq hh)).live A x)
    (hy : (rows (size_eq hh)).live A y) (hm : (allMaps (indexBits h) (halfBlock h) h).live A m)
    (j : Fin 3) (hw : 2^267*h ≤ w) :
    (LocalCosts.groupPins hh w).live A
      (fun b ↦ field (alphabetMap hh hw) (x b) (y b) (m b) j) := by
  intro i
  let k := (blocks h).symm i
  let e := finCongr (block_eq hh)
  have hw' : size h + 1 ≤ 2^w :=
    (size_bound hh).trans (Nat.pow_le_pow_right (by decide) (by omega))
  constructor
  · intro l
    exact live_bits.mp (live_congr (block_eq hh) (hm k (e.symm l)).1)
  · intro l
    exact live_bits.mp (live_congr (block_eq hh) (hm k (e.symm l)).2)
  · intro l
    exact address hc (hx k (e.symm l)) hw' j
  · intro l
    exact address hc (hy k (e.symm l)) hw' j

abbrev long (h : ℕ) := Long (indexBits h) (halfBlock h)
abbrev proofData (h : ℕ) := Evidence (indexBits h) (halfBlock h) (runSize h)

theorem first (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    SortGate.Connected (inputs (runSize h) h (size_eq hh)) (LocalCosts.groupPins hh w)
      (alphabetMap hh hw)
      (fun u ↦ block (before u.1 ∘ finProdFinEquiv))
      (fun u ↦ block u.2.localRows) (fun u ↦ u.2.firstMaps) 0 := by
  intro j
  apply Prepares.fixed
  intro n A x hc hx
  have h₁ := block_rows (hn := size_eq hh) (x := fun b ↦ before (x b).1 ∘ finProdFinEquiv)
    hc (fun i ↦ (hx.1 (finProdFinEquiv i)).1)
  exact connect hc h₁ (block_rows hc hx.2.1) hx.2.2.1 j hw

theorem second (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    SortGate.Connected (inputs (runSize h) h (size_eq hh)) (LocalCosts.groupPins hh w)
      (alphabetMap hh hw)
      (fun u ↦ block (u.2.localRows ∘ (middle _ _).symm))
      (fun u ↦ flat (slots hh) u.2.log.rows) (fun u ↦ u.2.log.mid) 0 := by
  intro j
  apply Prepares.fixed
  intro n A x hc hx
  have h₁ := block_rows (hn := size_eq hh)
    (x := fun b ↦ (x b).2.localRows ∘ (middle _ _).symm)
    hc (fun i ↦ hx.2.1 ((middle _ _).symm i))
  exact connect hc h₁ (flat_rows (slots hh) hx.2.2.2.1) hx.2.2.2.2.1 j hw

theorem third (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    SortGate.Connected (inputs (runSize h) h (size_eq hh)) (LocalCosts.groupPins hh w)
      (alphabetMap hh hw)
      (fun u ↦ flat (slots hh) (jump u.2.log.rows))
      (fun u ↦ block (after u.1 ∘ finProdFinEquiv)) (fun u ↦ u.2.log.last) 0 := by
  intro j
  apply Prepares.fixed
  intro n A x hc hx
  have h₁ := flat_rows (slots hh) (hn := size_eq hh)
    (x := fun b ↦ jump (x b).2.log.rows)
    (fun i d ↦ hx.2.2.2.1 (ShiftLeg.xor i d) d)
  have h₂ := block_rows (hn := size_eq hh) (x := fun b ↦ after (x b).1 ∘ finProdFinEquiv)
    hc (fun i ↦ (hx.1 (finProdFinEquiv i)).2)
  exact connect hc h₁ h₂ hx.2.2.2.2.2 j hw

end SuperlinearMcsp.SortPins
