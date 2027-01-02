/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortPins
import SuperlinearMcsp.NextChecks

/-!
# Comparing the three fields of the sorting record
-/

noncomputable section

namespace SuperlinearMcsp.SortPins

open ParityCost ThreeStage Router Padding
open Research.B2 Research.LookupBank Research.WireBuild Wires Compare
open scoped Classical

variable {N H n : ℕ}

theorem triple_bits {A : Set (Table n)} {x : Bits n → Triple (2^H)}
    (hx : (triples (2^H) H).live A x) :
    Ready A (both (bits H) (both (bits H) (bits H)) ∘ x) := by
  rintro (i|i|i)
  · exact (live_bits.mp hx.1) i
  · exact (live_bits.mp hx.2.1) i
  · exact (live_bits.mp hx.2.2) i

theorem triple_le (hn : N = 2^H) :
    ParityCost.Checks ((triples N H).pair (triples N H)) (fun x ↦ x.1 ≤ x.2) (12*H) := by
  subst N
  intro n A x hx
  have hh : Available (both (bits H) (both (bits H) (bits H))) (4*H+(4*H+4*H)) :=
    Available.lex (available_bits H) (Available.lex (available_bits H) (available_bits H))
  have hc := hh.le (triple_bits hx.1) (triple_bits hx.2)
  convert Build_mono hc (by omega : 4*H+(4*H+4*H) ≤ 12*H) using 1
  funext b
  exact Bool.eq_iff_iff.mpr (by simp)

theorem triple_lt (hn : N = 2^H) :
    ParityCost.Checks ((triples N H).pair (triples N H)) (fun x ↦ x.1 < x.2) (12*H) := by
  subst N
  intro n A x hx
  have hh : Available (both (bits H) (both (bits H) (bits H))) (4*H+(4*H+4*H)) :=
    Available.lex (available_bits H) (Available.lex (available_bits H) (available_bits H))
  have hc := hh _ _ _ (triple_bits hx.1) (triple_bits hx.2) (constant false)
  convert Build_mono hc (by omega : 0+(4*H+(4*H+4*H)) ≤ 12*H) using 1
  funext b
  exact Bool.eq_iff_iff.mpr (by simp [decideWith])

theorem increasing (hn : N = 2^H) (m : ℕ) :
    ParityCost.Checks ((triples N H).family (Fin m)) ThreeStage.increasing (m*(12*H+1)) :=
  Checks.neighbors (p := (· < ·)) (triple_lt hn) m

theorem nondecreasing (hn : N = 2^H) (m : ℕ) :
    ParityCost.Checks ((padded hn).family (Fin m)) ThreeStage.nondecreasing
      (m*(12*H+2+1)) :=
  Checks.neighbors (p := (· ≤ ·)) ((triple_le hn).marked_le (nilRow hn)) m

end SuperlinearMcsp.SortPins
