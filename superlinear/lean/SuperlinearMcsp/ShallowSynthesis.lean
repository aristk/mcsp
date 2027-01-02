/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowTransfer
import SuperlinearMcsp.ShallowBudget
import SuperlinearMcsp.ShallowMask

/-!
# Realizing the shallow inner circuits for the actual parameters
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler ColumnCircuit
open ColumnLayout (address redirect)
open scoped Classical

set_option maxRecDepth 4096 in
theorem synthesis : Synthesis := by
  obtain ⟨K,N,hK⟩ := budget
  refine ⟨K,N,?_⟩
  intro n hn c m z
  let r := n-z.h
  have he : z.h+r = n := Nat.add_sub_of_le z.high
  obtain ⟨t,v,B,ht,htr,hr,hnr,hwide,hv,hv',_,hb,hc,hcost⟩ :=
    hK n z.h r z.w z.F hn he z.gap z.wide z.room c z.allowance
  apply z.realize
  intro π data
  have hj (i : Fin r) : (cols z.h r i,0) ∈ pins (z.h+r) :=
    mem_pins (Fin.natAdd z.h i)
  have hm (a : ℕ) (b : Bits v) : Ready (fun g ↦ (g,0) ∈ pins (z.h+r))
      (fun x ↦ block v a b (address z.w (grid z.h r x).2.val)) (t+6) :=
    Ready.mask (cols z.h r) z.w a b ht htr hr hv' hj
  have hf : Ready (fun g ↦ (g,0) ∈ pins (z.h+r))
      (fun x ↦ decide (redirect z.w (grid z.h r x).2.val)) (t+4) :=
    Ready.redirect (cols z.h r) z.w ht htr hr hj
  obtain ⟨C,hC,hd,hg⟩ := assemble (w := z.w) (F := z.F) π data
    htr hwide hv hc hb (by omega) (z.high.trans hnr) hm hf
  exact ⟨C,hC,hd,hg.trans hcost⟩

end SuperlinearMcsp.Shallow
