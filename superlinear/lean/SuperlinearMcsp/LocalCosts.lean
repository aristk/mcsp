/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.PrefixBits
import SuperlinearMcsp.SortGate
import SuperlinearMcsp.RouterPins
import SuperlinearMcsp.TwoScales

/-!
# From two local circuit bounds to the compiler

Reindexing the calls does not add gates. The nine copies of the batch
share the guessed sorting record. Each of the copies has its own private
bits, including bits in the two subtrees of each recursive node.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

variable {U V : Type} {c : ℕ}

def Ports.pull (P : Ports U) (f : V → U) : Ports V where
  live A x := P.live A (f ∘ x)
  more h hs := P.more h hs

theorem Computes.pull {P : Ports U} {F : U → ZMod 2}
    (h : Computes P F c) (f : V → U) : Computes (P.pull f) (F ∘ f) c := by
  have hw : Prepares (P.pull f) P f 0 := Prepares.free (fun hx ↦ hx)
  simpa only [zero_add] using h.pre hw

end SuperlinearMcsp.ParityCost

namespace SuperlinearMcsp.LocalCosts

open ParityCost BatchRows RoutingValue ThreeStage Transfer Research.B2
open scoped Classical

variable {h w C h₀ : ℕ}

set_option exponentiation.threshold 300

abbrev Group (h w : ℕ) :=
  SortGate.Family (indexBits h) (halfBlock h) (Disagreements.Binary (W w))

def ungroup (hh : 256 ≤ h) (c : Group h w) : BatchRows.Family (levels h) (2^h) (W w) :=
  fun i ↦ Subcalls.relabel (finCongr (block_eq hh)) (c ((blocks h).symm i))

def groupPins (hh : 256 ≤ h) (w : ℕ) : Ports (Group h w) :=
  (BatchCost.rows h w (levels h)).pull (ungroup hh)

def Sorting (hh : 256 ≤ h) (hw : 2^267*h ≤ w) (C : ℕ) :=
  SortGate.Local (RouterPins.ports (wordBits h)) (groupPins hh w) (slots hh)
    (alphabetMap hh hw) (asRequest hh) (C * Transfer.batch h * (2^h*w))

def Row (D : Physical h w) (C : ℕ) :=
  ∀ (R : Circuit (2^h*w + 2^h*w)) (s : LocalData h w), FixedLayout D s →
    BlockCost (BatchCost.input h w) (BatchCost.small h w)
      (s.plan (BinaryRelation.asWeight R)) (C * (R.cost + 2^h*w))

def Locals (C h₀ : ℕ) := 27 ≤ C ∧
  ∀ (h w : ℕ), h₀ ≤ h → ∀ (hh : 256 ≤ h) (hw : 2^267*h ≤ w),
    Sorting hh hw C ∧ ∃ D : Physical h w, Works D ∧ Row D C

theorem primary (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    Router.inputs (wordBits h) ≤ 2 * Transfer.batch h * (2^h*w) := by
  have := stage_room hh
  have hu : wordBits h ≤ w := by unfold wordBits; omega
  calc
    _ ≤ 4 * (2^wordBits h * w) :=
      Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hu)
    _ = 2 * (2 * 2^wordBits h) * w := by rw [← Nat.mul_assoc 2 2]; ring
    _ = _ := by rw [← (lengths hh).2.1]; ac_rfl

set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

theorem local_test (hc : 27 ≤ C) {hh : 256 ≤ h} {hw : 2^267*h ≤ w}
    (hs : Sorting hh hw C) {D : Physical h w} (hr : Row D C)
    (R : Circuit (2^h*w + 2^h*w)) (s : Lists h w) (hf : ∀ j, FixedLayout D (s j)) :
    Computes (RouterPins.ports (wordBits h)) (value hh hw s (BinaryRelation.asWeight R))
      (28*C * Transfer.batch h * (R.cost + 2^h*w)) := by
  have hb := BatchCost.build (by omega : 1 ≤ h) (by omega : h ≤ w)
    (BatchCost.wired hh w) (levels h) s (fun i ↦ hr R (s i) (hf i))
  have ht := (hb.mono (BatchCost.estimate h w C R.cost hc)).pull (ungroup hh)
  have he := SortGate.build hs ht
  apply he.mono
  have ha := Nat.mul_le_mul_left (C * Transfer.batch h) (Nat.le_add_left (2^h*w) R.cost)
  simp only [Nat.mul_assoc] at ha ⊢
  omega

theorem compiler (l : Locals C h₀) : CompileValue.Compiler (28*C+2) h₀ := by
  intro h w hm hh hw
  obtain ⟨hs,D,hd,hr⟩ := l.2 h w hm hh hw
  refine ⟨D,hd,?_⟩
  intro R s hf
  obtain ⟨r,g,hsize,he⟩ := (local_test l.1 hs hr R s hf).output
    (RouterPins.read (wordBits h)) RouterPins.wired
  refine ⟨r,g,hsize.trans ?_,?_⟩
  · have hu := (primary hh hw).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left (2^h*w) R.cost))
    rw [Nat.add_mul,Nat.add_mul,Nat.add_comm]
    exact Nat.add_le_add le_rfl hu
  · intro x hx
    simpa only [RouterPins.read,RouterPins.restore x hx] using he x hx

theorem reduction {P : TwoScales.EvaluatorProgram} (l : Locals C h₀)
    (hi : TwoScales.Implements P) (hc : TwoScales.Compression P) :
    ∃ d N : ℕ, 0 < d ∧ (∀ j, N ≤ j → Selection.sigmaDenominator j = d) ∧
      Claims.UniformAt (d : ℝ)⁻¹ ∧ Claims.FixedAt (d : ℝ)⁻¹ :=
  TwoScales.reduction (compiler l) hi hc

end SuperlinearMcsp.LocalCosts
