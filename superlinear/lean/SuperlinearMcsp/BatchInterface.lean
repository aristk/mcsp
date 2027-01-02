/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BatchProgram
import SuperlinearMcsp.BatchAlphabet

/-!
# Local assumptions for the batch induction

The descriptions depend only on the support. Each weighting is verified
after those descriptions have been fixed.
-/

noncomputable section

namespace SuperlinearMcsp.BatchRows

open Finset Subcalls Records Splice Disagreements LookupRows
open scoped Classical

variable {X W R : Type} {k m q : ℕ} [CommRing R] [Fintype X] [DecidableEq X] [Fintype W]

def CorrectLevel (s : Stage X W k m q) (L : Finset (Binary W)) (F : Pair X → R) :=
  ∀ d : Input X (Fin k), (∀ i, split s.e d.data.1 i ∈ L) →
    sumTest F s.e s.addr s.τ s.code s.seed s.fixed d = if target s.e d then 1 else 0

theorem prepend {d : ℕ} (F : Pair X → R) (e : Prefixes (Fin (q+q)) (Fin k))
    (s : Stage X W k m q) (t : Fin d → Stage X W k m q) (L : Finset (Binary W))
    (hp : Collects (k / 2^20) s.collect) (hs : CorrectLevel s L F)
    (ht : Exact (s.extend L) (run F e d t)) :
    Exact L (run F e (d+1) (Fin.cases s t)) := by
  apply step (s := s) (t := t) F e _ ht
  apply Setup.implements (F := F) (s := s) _ (s.extends_alphabet L) hs
  rwa [Fintype.card_fin]

end SuperlinearMcsp.BatchRows
