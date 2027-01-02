/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.XorNetwork

/-!
# Splitting the XOR mask of a repeated edge

The low digits permute a field of bits. The high digits translate
the copy index. Both transformations are independent of the bit values.
-/

noncomputable section

namespace SuperlinearMcsp.BundleIndex

open Router ShiftLeg

variable {ℓ p w : ℕ}

def join (h : ℓ = p+w) : Address p w ≃ Word ℓ :=
  (addr p w).trans (finCongr (congrArg (2^·) h.symm))

theorem split_xor (h : ℓ = p+w) (i j : Word ℓ) :
    (join h).symm (xor i j) = change ((join h).symm i) ((join h).symm j) :=
  Prod.ext (Fin.ext Nat.xor_div_two_pow) (Fin.ext Nat.xor_mod_two_pow)

theorem split_shift (h : ℓ = p+w) (i : Word p) (j : Word w) (d : Word ℓ) :
    (join h).symm (xor (join h (i,j)) d) =
      (xor i ((join h).symm d).1, xor j ((join h).symm d).2) := by
  rw [split_xor, Equiv.symm_apply_apply]
  rfl

theorem join_xor (h : ℓ = p+w) (i j : Address p w) :
    join h (change i j) = xor (join h i) (join h j) := by
  apply (join h).symm.injective
  simp only [split_xor,Equiv.symm_apply_apply]

theorem split_zero (h : ℓ = p+w) : (join h).symm 0 = (0,0) :=
  Prod.ext (Fin.ext (Nat.zero_div _)) (Fin.ext (Nat.zero_mod _))

theorem join_val (h : ℓ = p+w) (i : Word p) (j : Word w) :
    (join h (i,j)).val = j.val + 2^w*i.val := rfl

theorem shift_zero {d : Word ℓ} (h : ℓ = p+w) :
    ((join h).symm d).1 = 0 ↔ d.val < 2^w := by
  rw [Fin.ext_iff]
  change d.val / 2^w = 0 ↔ _
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos w)

end SuperlinearMcsp.BundleIndex
