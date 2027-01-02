/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ParityProbe

/-!
# Real density bound and the explicit relation on two lists
-/

noncomputable section

namespace SuperlinearMcsp.ParityProbe

open Filler

set_option exponentiation.threshold 300
set_option maxRecDepth 4096
open scoped Classical

variable {h k w n : ℕ}

abbrev Words (k w : ℕ) := Fin k → Fin w → Bool

def lists (k w : ℕ) (z : Bits (k*w+k*w)) : Words k w × Words k w :=
  (fun i j ↦ z ((finProdFinEquiv (i,j)).castAdd (k*w)),
   fun i j ↦ z (Fin.natAdd (k*w) (finProdFinEquiv (i,j))))

theorem lists_injective : Function.Injective (lists k w) := by
  intro z z' e
  funext j
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) j
  · obtain ⟨⟨a,b⟩,rfl⟩ := (@finProdFinEquiv k w).surjective l
    exact congrFun (congrFun (congrArg Prod.fst e) a) b
  · obtain ⟨⟨a,b⟩,rfl⟩ := (@finProdFinEquiv k w).surjective l
    exact congrFun (congrFun (congrArg Prod.snd e) a) b

/-- At these lengths the fractional allowance is an integer. -/
theorem real_density (hh : 264 ≤ h) (hk : k = 2^h)
    (hu : (n : ℝ) ≤ (2 : ℝ) ^ ((1+1/2^264 : ℝ)*(k*w))) :
    n ≤ 2 ^ (k*w + k*w / 2^264) := by
  have hd : (2:ℕ)^264 ∣ k*w := by
    rw [hk]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hh) w
  have he : (1+1/2^264 : ℝ)*(k*w) = ((k*w + k*w / 2^264 : ℕ) : ℝ) := by
    rw [Nat.cast_add,Nat.cast_div_charZero hd,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      add_mul,one_mul,div_mul_eq_mul_div,one_mul]
  rw [he,Real.rpow_natCast] at hu
  exact_mod_cast hu

theorem admits_relation (hh : 264 ≤ h) (hk : k = 2^h)
    (R : Finset (Words k w × Words k w))
    (hperm : ∀ x y, (∃ π : Equiv.Perm (Fin k), ∀ i, x i = y (π i)) → (x,y) ∈ R)
    (hcard : (R.card : ℝ) ≤ (2 : ℝ) ^ ((1+1/2^264 : ℝ)*(k*w)))
    (p : ParityProbe (k*w))
    (htest : ∀ z, p.score z = if lists k w z ∈ R then 1 else 0) : Admits k w p := by
  constructor
  · rintro z ⟨π,hπ⟩
    rw [htest,ite_eq_left (hperm _ _ ⟨π,fun i ↦ funext (hπ i)⟩)]
  · have hs : p.accepted.image (lists k w) ⊆ R := by
      intro r hr
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hr
      have hh' := (Finset.mem_filter.mp hz).2
      by_contra hn
      exact hh' ((htest z).trans (ite_eq_right hn))
    rw [← Finset.card_image_of_injective p.accepted lists_injective]
    exact (Finset.card_le_card hs).trans (real_density hh hk hcard)

end SuperlinearMcsp.ParityProbe
