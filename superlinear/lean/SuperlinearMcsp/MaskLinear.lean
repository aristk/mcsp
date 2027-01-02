/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.UniformMasks
import SuperlinearMcsp.Linearity

/-!
# From common neighbors to one linear map

The two and three argument XOR bounds apply to all tested masks,
including masks outside the graph of the nearest-point extension.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Neighbors Splice

variable {n : ℕ}

theorem weight_eq (x : Bits n) : Splice.weight x = Linearity.weight x :=
  weight_sum x

theorem linearize (M : Bits n → Bits n → Prop) (x g : Bits n → Bits n)
    (hu : Unions M (loss n)) (hm : ∀ s, M (x s) (g s))
    (hn : (∑ s, (Nearest.hamming s (x s) : ℝ)) ≤ (Fintype.card (Bits n) : ℝ) * delta * n) :
    ∃ rows : Fin n → Bits n,
      (∀ b c, M b c →
        (Nearest.hamming (Linearity.linearMap rows b) c : ℝ) ≤ 2 ^ 12 * delta * n) ∧
      ∀ y, |(Splice.weight (Linearity.linearMap rows y) : ℝ) - Splice.weight y| ≤
        2 ^ 12 * delta * n := by
  have hav : Linearity.average (fun s ↦ (Linearity.nearestError x s : ℝ)) ≤ delta * n := by
    apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)).mpr
    rw [show Fintype.card (Bits n) = 2 ^ n from Nearest.card_V n,
      Nat.cast_pow, Nat.cast_ofNat, mul_assoc, mul_comm ((2 : ℝ) ^ n)] at hn
    exact hn
  have ht : Linearity.twoXorsBound M delta := by
    intro b c d f hb hd
    simpa only [weight_eq] using close_real (hu.xor_two hb hd)
  have ht' : Linearity.threeXorsBound M delta := by
    intro b c d f u v hb hd hv
    simpa only [weight_eq] using close_real (hu.xor_three hb hd hv)
  obtain ⟨rows, hrows, hw⟩ :=
    Linearity.nearest_xor_linearization M delta x g hm hav ht ht'
  exact ⟨rows,hrows,by simpa only [weight_eq] using hw⟩

end SuperlinearMcsp.Records
