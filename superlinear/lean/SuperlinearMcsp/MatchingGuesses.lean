/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingWires
import SuperlinearMcsp.ControlCost

/-!
# Encoding the four lists, three subsets and two maps
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open ParityCost
open BatchRows (K W X rowCount slotsPerBank)
open Research.LookupBank Research.B2 Research.WireBuild Wires
open scoped Classical

variable {h w : ℕ}

abbrev decisions (h w : ℕ) := Choice (X h w) (rowCount h) (slotsPerBank h)
abbrev Request (h w : ℕ) := Leaf.Call h w × decisions h w

abbrev four (n : ℕ) : Ports (Records.Prescribed (Fin n)) :=
  let v := binary n
  v.pair (v.pair (v.pair v))

abbrev guesses (h w : ℕ) : Ports (decisions h w) :=
  let f := flags (Fin (rowCount h))
  (four (2^h*w)).pair (f.pair (f.pair (f.pair ((maps h).pair (maps h)))))

abbrev incoming (h w : ℕ) := (BatchCost.input h w).pair (guesses h w)

def guessCost (h w : ℕ) :=
  let a := rowCount h * 2
  let d := slotsPerBank h * (h-6+1)
  4*(2^h*w)+3 + (a + (a + (a + (d+d+1)+1)+1)+1)+1

theorem compact (hh : 256 ≤ h) (w : ℕ) : Compact (guesses h w) (guessCost h w) := by
  have hc := Compact.binary (2^h*w)
  have hu : Compact (four (2^h*w)) (4*(2^h*w)+3) :=
    (hc.pair (hc.pair (hc.pair hc))).mono (by omega)
  have hf := ChoicePorts.compact_flags (Fin (rowCount h))
  rw [Fintype.card_fin] at hf
  have hm := (Compact.integer (length hh)).array (slotsPerBank h)
  exact hu.pair (hf.pair (hf.pair (hf.pair (hm.pair hm))))

def flagCost (h : ℕ) :=
  let t := RowPins.countCost (rowCount h) (h+1)
  t+(rowCount h*2+t+1)+1

theorem subset_check (h w : ℕ) :
    Checks (incoming h w) (fun u ↦ u.2.2.2.1 ⊆ u.2.2.1) (rowCount h * 2) := by
  have test (i : Fin (rowCount h)) : Checks (incoming h w)
      (fun u ↦ i ∈ u.2.2.2.1 → i ∈ u.2.2.1) 1 := by
    intro n A x hx
    convert gate (ready (hx.2.2.2.1 i)) (ready (hx.2.2.1 i)) (fun a b ↦ !a || b) using 1
    funext b
    apply Bool.eq_iff_iff.mpr
    simp [Function.comp_def]
  have ha := Checks.all (F := fun (i : Fin (rowCount h)) (u : Request h w) ↦ i ∈ u.2.2.2.1 → i ∈ u.2.2.1) test
  rw [Fintype.card_fin] at ha
  exact ha.congr (fun _ ↦ ⟨fun h _ ↦ h _,fun h _ hi ↦ h hi⟩)

theorem legal_check (h w : ℕ) :
    Checks (incoming h w) (fun u ↦ legal (2^h / 2^20) u.2.2) (flagCost h) := by
  have hc := RowPins.subset_gates (RowPins.length h) (2^h/2^20) ((Nat.div_le_self _ _).trans (Nat.le_add_right _ _))
  have hj : Prepares (incoming h w) (flags (Fin (rowCount h))) (fun u ↦ u.2.2.1) 0 :=
    Prepares.free (fun hx ↦ hx.2.2.1)
  have hf : Prepares (incoming h w) (flags (Fin (rowCount h))) (fun u ↦ u.2.2.2.2.1) 0 :=
    Prepares.free (fun hx ↦ hx.2.2.2.2.1)
  exact (hc.free hj).and ((subset_check h w).and (hc.free hf))

theorem factor (s : Data h w) (p : ParityProbe (2^h*w)) {a : ℕ}
    (ht : Computes (incoming h w) (fun u ↦ s.weight u.1 u.2 p.weight) a) :
    Computes (incoming h w) (fun u ↦ (s.row p.weight).factor u.1 u.2)
      (flagCost h+a+1) := by
  apply ((legal_check h w).computes.mul ht).congr
  intro u
  have hu : (-1 : ZMod 2) = 1 := by decide
  simp only [Layer.row, K, Fintype.card_fin, hu, one_pow, mul_one]
  split <;> simp

end SuperlinearMcsp.MatchingBatch
