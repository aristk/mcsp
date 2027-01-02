/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ParityRow
import SuperlinearMcsp.RoutingCompiler

/-!
# Proposition 9 for arbitrary parity tests

The alphabet restriction applies on every local assignment. At a visit
the chosen relation test can itself have arbitrarily many accepting
paths. Only the sum in the field controls the recursive cancellation.
-/

noncomputable section

namespace SuperlinearMcsp.ParityProbe

open BatchRows LocalCosts ShortCompiler RoutingValue RowPins Disagreements
open ParityCost ThreeStage Transfer

variable {h w : ℕ}

set_option exponentiation.threshold 300
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

def scale := RowPins.coefficient 65568

theorem scale_min : 512 ≤ scale := by decide

theorem scalar : 28 * scale + 2 = RoutingCompiler.constant := by decide

theorem physical (hh : 256 ≤ h) (hw : 2^267*h ≤ w) :
    ∃ D : Physical h w, Works D ∧ ∀ (p : ParityProbe (2^h*w)) (s : LocalData h w),
      FixedLayout D s →
      BlockCost (BatchCost.input h w) (BatchCost.small h w)
        (s.plan p.weight) (scale * (p.cost + 2^h*w)) := by
  obtain ⟨τ,hspread,hr⟩ := Rigid.exists_spreading_rigid w (by omega)
  obtain ⟨code,hs,hcode⟩ := CodeShortCompiler.encoders w (Nat.zero_le _)
  have hw' : 2*h ≤ w := by omega
  obtain ⟨f,hf,hmove⟩ := ShortCompiler.collect RoutingCompiler.collectors hh hw'
  refine ⟨configure hh hw' τ code f,⟨hspread,hr,hs,hf⟩,?_⟩
  intro p s hfixed
  obtain ⟨_,_,rfl⟩ := hfixed
  apply block (C := 65568) hh hw' _ p rfl rfl rfl hmove hcode
  · rw [rowCount,Nat.add_mul]
    omega
  · exact le_rfl

theorem evaluator (hh : 256 ≤ h) (hw : 2^267*h ≤ w) (p : ParityProbe (2^h*w))
    (hr : Admits (2^h) w p) :
    ∃ s : Lists h w, Correct hh hw s p.weight ∧
      Computes (RouterPins.ports (wordBits h)) (value hh hw s p.weight)
        (28*scale * Transfer.batch h * (p.cost + 2^h*w)) := by
  obtain ⟨D,hd,hcost⟩ := physical hh hw
  obtain ⟨s,hfixed,hs⟩ := BatchRows.batch hd hh hw (contains hr) (size_upper hr)
    (alphabet_bound hh hw)
  refine ⟨s,of_batch hh hw (hs _ _ p.supported (normalized hr)),?_⟩
  have hc := scale_min
  have ha := SortPins.sorting hc hh hw (blankScans _ _ _ _ (size_eq hh) (block_eq hh))
    (Nat.mul_le_mul_left _ (by omega))
  have hb := BatchCost.build (by omega : 1 ≤ h) (by omega : h ≤ w)
    (BatchCost.wired hh w) (levels h) s (fun i ↦ hcost p (s i) (hfixed i))
  have ht := (hb.mono (BatchCost.estimate h w scale p.cost (by omega))).pull (ungroup hh)
  apply (SortGate.build ha ht).mono
  have hu := Nat.mul_le_mul_left (scale * Transfer.batch h) (Nat.le_add_left (2^h*w) p.cost)
  simp only [Nat.mul_assoc] at hu ⊢
  omega

/-- All primary bits of the larger test are charged. -/
theorem transfer (hh : 256 ≤ h) (hw : 2^267*h ≤ w) {p : ParityProbe (2^h*w)}
    (hr : Admits (2^h) w p) :
    Enumeration.Feasible (Router.inputs (wordBits h))
      (RoutingCompiler.constant * Transfer.batch h * (p.cost + 2^h*w))
      (Router.check (wordBits h)) := by
  obtain ⟨s,hcorrect,himpl⟩ := evaluator hh hw p hr
  obtain ⟨r,g,hsize,he⟩ := himpl.output (RouterPins.read (wordBits h)) RouterPins.wired
  refine ⟨r,g,hsize.trans ?_,?_⟩
  · have hu := (primary hh hw).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left (2^h*w) p.cost))
    rw [← scalar,Nat.add_mul,Nat.add_mul,Nat.add_comm]
    exact Nat.add_le_add le_rfl hu
  · intro x hx
    apply CompileValue.boolean
    rw [he x hx,hcorrect,RouterPins.read,RouterPins.restore x hx]
    exact if_congr ((Router.check_pack _).trans (Router.check_iff _).symm) rfl rfl

theorem one_length {A : ℕ} (hh : 256 ≤ h) (hw : 2^267*h ≤ w)
    (ha : 0 < A) (hn : cutoff RoutingCompiler.constant A ≤ (wordBits h).log2)
    {p : ParityProbe (2^h*w)} (hr : Admits (2^h) w p)
    (hs : p.cost + 2^h*w ≤ 2^h*h*2^(h.log2/(8*A)+1)) :
    Enumeration.Feasible (Router.inputs (wordBits h))
      (CompileValue.allowance A (wordBits h)) (Router.check (wordBits h)) := by
  obtain ⟨r,g,hg,he⟩ := transfer hh hw hr
  exact ⟨r,g,route hh ha hn hg hs,he⟩

end SuperlinearMcsp.ParityProbe
