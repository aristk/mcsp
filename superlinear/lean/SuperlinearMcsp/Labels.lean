/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LoopRuleEval
import SuperlinearMcsp.ParallelFamily
import SuperlinearMcsp.RecordCode

/-!
# Uniform short rules with a separately charged external string
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead
open scoped Classical

variable {V E F L M : Type} {p q n g t d D k m v b s l a T : ℕ}

abbrev Inputs (m : ℕ) := Bits → ZMod m

variable (A : Family (Inputs m) V E p d) [Fintype V]

structure Sizes (r : Rules A L s) (a T : ℕ) : Prop where
  fixed : ∀ i x y, (r.external i x y).length = (r.external i [] y).length
  each : ∀ i x y, (r.external i x y).length ≤ a
  total : ∀ i x, (∑ y, (r.external i x y).length) ≤ T

def Labels (s a T : ℕ) := ∃ (L : Type) (r : Rules A L s), Sizes A r a T

variable {A}

theorem Labels.mono {s' a' T' : ℕ} (h : A.Labels s a T) (hs : s ≤ s') (ha : a ≤ a')
    (ht : T ≤ T') : A.Labels s' a' T' := by
  obtain ⟨L,r,hr⟩ := h
  let r' : Rules A L s' := ⟨r.code.resize hs,r.table,r.label,r.external,r.agrees⟩
  exact ⟨L,r',hr.fixed,fun i x y ↦ (hr.each i x y).trans ha,
    fun i x ↦ (hr.total i x).trans ht⟩

theorem Labels.absorb [Fintype E] (h : A.Labels s a T) (z : Word p)
    (hw : ∀ i j, A.width i j < 2 ^ b) :
    (A.absorb z).Labels (s + LoopRules.length d b) a T := by
  obtain ⟨L,r,hr⟩ := h
  exact ⟨_,LoopRules.absorb A r z hw,hr.fixed,hr.each,hr.total⟩

theorem Labels.parallel (h : A.Labels s a T) (hk : D = d*k) (hp : 0 < k) :
    (ParallelRules.expand A hk hp).Labels s a T := by
  obtain ⟨L,r,hr⟩ := h
  exact ⟨_,ParallelRules.rules A r hk hp,hr.fixed,hr.each,hr.total⟩

end SuperlinearMcsp.RegularNetwork.Family
