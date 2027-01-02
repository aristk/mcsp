/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GraphEnergy
import SuperlinearMcsp.MatrixBound

/-!
# Shared field length from normalized energy

The estimate includes empty graphs and zero-width wires. The loss of
a factor of two from counting incidences is harmless here.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open Router Price GlobalPrice
open scoped Classical

variable {V E : Type} {p d : ℕ} [Fintype V] [Fintype E]

theorem shared_energy (S : Shape V E p d) (w : Width p E) :
    ((∑ e, w e : ℕ) : ℝ)^beta ≤ S.energy w := by
  have hp := Price.parameters.1
  rcases isEmpty_or_nonempty (Word p × E) with h | h
  · rw [Fintype.sum_empty, Nat.cast_zero, Real.zero_rpow (by linarith : beta ≠ 0)]
    exact S.energy_nonneg w
  rw [Nat.cast_sum]
  have hw := Flow.matrix_power (x := fun e ↦ (w e:ℝ)) (by intros; positivity)
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity))
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  exact_mod_cast S.field_bound

theorem shared_len (S : Shape V E p d) (w : Width p E) (x y : ℕ)
    (h : S.energy w * (x:ℝ)^beta ≤ (y:ℝ)^beta) :
    (∑ e, w e) * x ≤ y := by
  have hb : 0 < beta := by linarith [Price.parameters.1]
  have hh : ((∑ e, w e : ℕ) : ℝ) * x ≤ (y:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hb).mp
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (S.shared_energy w) (by positivity)).trans h
  exact_mod_cast hh

end SuperlinearMcsp.RegularNetwork.Shape
