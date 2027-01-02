/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BlankCost
import SuperlinearMcsp.ShortCompiler

/-!
# The fixed blank-order interface from live sorting ports

The marked blank flag and the low address bits give the inputs needed by
the deterministic blank scan.
-/

noncomputable section

namespace SuperlinearMcsp.ShortCompiler

open ParityCost ThreeStage Research.B2 Research.LookupBank Research.WireBuild Wires
open SuperlinearMcsp.Padding SuperlinearMcsp.SortPins

theorem marked_scans {α : Type} [LinearOrder α] (P : Ports α) (d : α) {s h : ℕ}
    (hm : s+s = 2^h) :
    ParityCost.Checks (((P.marked d).family (Fin (s+s))).pair (maps (s+s) h))
      (fun z ↦ Blanks z.1 z.2.p) ((s+s)*(8*h+4)) := by
  intro n A x hx
  let y : Bits n → Row (s + s) α :=
    fun b i ↦ (x b).1 i
  let p : Bits n → Fin (s + s) → Fin (s + s) :=
    fun b i ↦ (x b).2.p i
  have hy : ∀ i, blankAt y i ∈ A := by
    intro i
    have hflag : (blank ∘ fun b ↦ (x b).1 i) ∈ A := (hx.1 i).1
    have he : blankAt y i = blank ∘ (fun b ↦ (x b).1 i) := by
      funext b
      change decide ((x b).1 i = ⊤) = blank ((x b).1 i)
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using (blank_true ((x b).1 i)).symm
    rw [he]
    exact hflag
  have hp : ∀ (i : Fin (s + s)) (j : Fin h),
      (fun b ↦ (p b i).val.testBit j.val) ∈ A := by
    intro i j
    change (fun b ↦ ((x b).2.p i).val.testBit j.val) ∈ A
    exact (hx.2 i).2 j
  exact Padding.blanks_build hm y p hy hp

theorem blankScans : BlankScans := by
  intro ℓ s H h hn hm
  exact marked_scans (triples _ H) (nilRow hn) hm

end SuperlinearMcsp.ShortCompiler
