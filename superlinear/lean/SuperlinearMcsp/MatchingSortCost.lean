/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingSort

/-!
# The three sorting stages with 16 to the power e blocks
-/

noncomputable section

namespace SuperlinearMcsp.MatchingSort

open ParityCost ThreeStage Router Padding SingleBatch SortPins
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {h w n c : ℕ} {A : Set (Table n)}

set_option exponentiation.threshold 300

abbrev Group (h w : ℕ) :=
  SortGate.Family (width h) (halfBlock h) (Disagreements.Binary (Fin w))

def ungroup (hh : 256 ≤ h) (c : Group h w) : MatchingBatch.Family h w (levels h) :=
  fun i ↦ Subcalls.relabel (finCongr (block_eq hh)) (c ((blocks h).symm i))

def groupPins (hh : 256 ≤ h) (w : ℕ) : Ports (Group h w) :=
  (MatchingBatch.ports h w (levels h)).pull (ungroup hh)

theorem primary (hh : 256 ≤ h) :
    Prepares (RouterPins.ports (wordBits h))
      (request (width h) (halfBlock h) (wordBits h)) (asRequest hh) 0 := by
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

variable {hh : 256 ≤ h}

theorem connect {x y : Bits n → SortGate.WordRows (width h) (halfBlock h)}
    {m : Bits n → SortGate.WireMaps (width h) (halfBlock h)}
    (hc : Constants A) (hx : (rows (size_eq hh)).live A x)
    (hy : (rows (size_eq hh)).live A y) (hm : (allMaps (width h) (halfBlock h) h).live A m)
    (j : Fin 3) (hw : 2^267*h ≤ w) :
    (groupPins hh w).live A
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

theorem first (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    SortGate.Connected (inputs (runSize h) h (size_eq hh)) (groupPins hh w)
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
    SortGate.Connected (inputs (runSize h) h (size_eq hh)) (groupPins hh w)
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
    SortGate.Connected (inputs (runSize h) h (size_eq hh)) (groupPins hh w)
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

theorem sorting {C : ℕ} (hC : 512 ≤ C) (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    (ho : Orders (size_eq hh) h c) (hc : c ≤ (halfBlock h+halfBlock h)*(16*w)) :
    SortGate.Local (RouterPins.ports (wordBits h)) (groupPins hh w) (slots hh)
      (alphabetMap hh hw) (asRequest hh) (C * batch h * (2^h*w)) := by
  have ht : 2^width h * runSize h = halfBlock h + halfBlock h := by
    have := Fintype.card_congr (slots hh)
    simpa only [Fintype.card_prod,Fintype.card_fin] using this
  have hs : 1 ≤ halfBlock h := Nat.two_pow_pos _
  have hb : 1 ≤ 2^width h := Nat.two_pow_pos _
  have hb' : 2^width h ≤ halfBlock h + halfBlock h := by
    have hx := (Nat.le_mul_of_pos_left _ hb).trans (dimension hh)
    omega
  have hH : wordBits h+1 ≤ w := by
    have := (stages hh).2
    unfold wordBits
    omega
  have ht' := total_le hb hs hb' ht hH (by omega : h+1 ≤ w)
  have hg := scan_le hb hs hb' ht hH hc
  refine certificate (primary hh) (compact_witness _ (size_eq hh) (block_eq hh))
    (scan (slots hh) ho) (first hh hw) (second hh hw) (third hh hw) ?_
  have hE : 2^width h*((halfBlock h+halfBlock h))*w = batch h*(2^h*w) := by
    rw [block_eq hh,← batch_pow h,Nat.mul_assoc]
  rw [hE] at ht' hg
  rw [Nat.mul_assoc C]
  have hw' : 1 ≤ w := by omega
  have hi : 1 ≤ batch h * (2^h*w) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.two_pow_pos h) hw')
  exact le_trans (by omega) (Nat.mul_le_mul_right _ hC)

end SuperlinearMcsp.MatchingSort
