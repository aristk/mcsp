/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ParallelRules

/-!
# Parallel expansion with no change in record length
-/

noncomputable section

namespace SuperlinearMcsp.ParallelRules

open RegularNetwork RegularNetwork.Shape Router WordRead LocalProduct GraphPackets SlotPrice
open scoped Classical

variable {V E L X R : Type} {p d D k n m : ℕ}

variable (A : Family (X → ZMod m) V E p d) (r : Rules A L n)
variable (hk : D = d*k) (h : 0 < k)

def expand := A.expand hk (fun i ↦ factor hk h (A.factors i))

def rules : Rules (expand A hk h) L n where
  code := r.code
  table l x u := r.table l x (panel hk h u)
  label := r.label
  external := r.external
  agrees i x a v y := r.agrees i x a v (panel hk h y)

variable [Fintype V] [Fintype E]

theorem unchanged : (expand A hk h).value = A.value :=
  Fintype.sum_congr _ _ fun i ↦ value hk h (A.shape i) (A.width i) (A.factors i)

omit [Fintype E] [Fintype V] in
theorem width {a : ℕ} (hm : A.Bound a) : (expand A hk h).Bound a :=
  fun i ↦ parallel_bound (A.width i) h (hm i)

theorem power {b : ℝ} (hb : A.EnergyBound b) :
    (expand A hk h).EnergyBound (b + (D:ℝ)^Price.beta * (A.positions:ℝ)^Price.beta) :=
  fun i ↦ ((A.shape i).parallel_energy hk (A.width i) h).trans (add_le_add (hb i) le_rfl)

end SuperlinearMcsp.ParallelRules
