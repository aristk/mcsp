/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortDimensions
import SuperlinearMcsp.BatchSupport

/-!
# Proposition 9 at the level of test values

One fixed family of lists defines an evaluator at the larger length.
It works for every input and every admissible system of coefficients.
The cost of compiling this evaluator to a circuit is a separate issue.
-/

noncomputable section

namespace SuperlinearMcsp.RoutingValue

open Finset Subcalls Neighbors Splice Disagreements BatchRows ThreeStage
open scoped Classical

variable {h w : ℕ}

set_option exponentiation.threshold 300

def alphabetMap (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    Fin (ThreeStage.size h + 1) ↪ Binary (W w) :=
  Records.address _ _ ((size_bound hh).trans (Nat.pow_le_pow_right (by decide) (by omega)))

def alphabet (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :=
  univ.image (alphabetMap hh hw)

theorem alphabet_bound (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    (alphabet hh hw).card ≤ 2^(2*h) :=
  card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact size_bound hh)

def blocks (h : ℕ) : Router.Word (indexBits h) ≃ Count (Transfer.levels h) :=
  finCongr (Transfer.batch_pow h).symm

abbrev Lists (h w : ℕ) := Fin (Transfer.levels h) → LocalData h w
abbrev Input (h : ℕ) := Router.Instance (Transfer.wordBits h)

variable {R : Type} [CommRing R]

def value (hh : 256 ≤ h) (hw : 2^267*h ≤ w) (s : Lists h w)
    (F : Pair (X h w) → R) (z : Input h) :=
  longTest (slots hh) (alphabetMap hh hw)
    (reindex (blocks h) (finCongr (block_eq hh)) (run F (routing hh) (Transfer.levels h) s))
    (asRequest hh z)

def Correct (hh : 256 ≤ h) (hw : 2^267*h ≤ w) (s : Lists h w)
    (F : Pair (X h w) → R) :=
  ∀ z, value hh hw s F z = if Router.check (Transfer.wordBits h) (Router.pack z) then 1 else 0

theorem of_batch (hh : 256 ≤ h) (hw : 2^267*h ≤ w) {s : Lists h w}
    {F : Pair (X h w) → R}
    (hs : Exact (alphabet hh hw) (run F (routing hh) (Transfer.levels h) s)) :
    Correct hh hw s F := by
  intro z
  have ha (a) : alphabetMap hh hw a ∈ alphabet hh hw := mem_image_of_mem _ (mem_univ a)
  have he := reindex_exact (blocks h) (finCongr (block_eq hh)) hs
  refine (longTest_eq (slots hh) ha he (asRequest hh z) (dimension hh) (run_size hh)).trans ?_
  exact if_congr ((good_asRequest hh z).trans (Router.check_pack z).symm) rfl rfl

theorem from_support (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    {S : Finset (Pair (X h w))} (lo : Records.Contains (BinaryRelation.layout (2^h) w) S)
    (hi : S.card ≤ 2^(2^h*w) * 2^allowance (2^h*w)) :
    ∃ s : Lists h w, AllWeights S (fun _ _ F ↦ Correct hh hw s F) := by
  obtain ⟨s,hs⟩ := BatchRows.from_support hh hw lo hi (alphabet_bound hh hw)
  exact ⟨s,fun K _ F hf hn ↦ of_batch hh hw (hs K F hf hn)⟩

theorem from_circuit (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    {C : Research.B2.Circuit (2^h*w+2^h*w)} (hC : Claims.Admits (2^h) w C) :
    ∃ s : Lists h w, Correct hh hw s (BinaryRelation.asWeight C) := by
  obtain ⟨s,hs⟩ := BatchRows.from_circuit hh hw hC (alphabet_bound hh hw)
  exact ⟨s,of_batch hh hw hs⟩

end SuperlinearMcsp.RoutingValue
