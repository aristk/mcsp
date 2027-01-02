/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GlobalDecompose

/-!
# Counting the two directions of each unordered pair

The formulas retain both summands even when the directions lead to
the same position.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Shape

open GlobalDecompose

variable {d : ℕ}

def directions (d : ℕ) : Fin d ⊕ PairRef d × Fin 2 ≃ Fin d × Fin d where
  toFun
    | .inl i => (i,i)
    | .inr (ij,k) => if k = 0 then ij.1 else ij.1.swap
  invFun x :=
    if h : x.1 = x.2 then .inl x.1
    else if h' : x.1 < x.2 then .inr (⟨x,h'⟩,0)
    else .inr (⟨x.swap,show x.2 < x.1 by omega⟩,1)
  left_inv := by
    rintro (i|⟨⟨⟨i,j⟩,h⟩,k⟩)
    · simp
    · change i < j at h
      by_cases hk : k = 0
      · simp [hk,h,ne_of_lt h]
      · simp [show k = 1 by omega,ne_of_gt h,not_lt_of_ge h.le]
  right_inv := by
    rintro ⟨i,j⟩
    by_cases h : i = j
    · simp [h]
    · by_cases h' : i < j <;> simp [h,h']

theorem pair_double (f : Fin d → ℕ) :
    (∑ i, f i) + (∑ ij : PairRef d, (f ij.1.1 + f ij.1.2)) = d * ∑ i, f i := by
  have he := Equiv.sum_comp (directions d) (fun x ↦ f x.1)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type] at he
  conv_rhs at he => rw [Fintype.sum_prod_type]
  simpa [directions,Fin.sum_univ_two,Finset.mul_sum] using he

theorem pair_mass (hd : 1 ≤ d) (f : Fin d → ℕ) :
    (∑ ij : PairRef d, (f ij.1.1 + f ij.1.2)) = (d-1) * ∑ i, f i := by
  have h := pair_double f
  have he : (d-1)*(∑ i, f i) + (∑ i, f i) = d * ∑ i, f i := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
  omega

theorem pair_card (hd : 1 ≤ d) :
    Fintype.card (PairRef d) * 2 = (d-1)*d := by
  simpa using pair_mass hd (fun _ ↦ 1)

end SuperlinearMcsp.RegularNetwork.Shape
