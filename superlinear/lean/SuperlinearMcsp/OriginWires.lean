/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.InitCost

/-!
# Addressing non-power-of-two input intervals

An address with a fixed offset and stride is a sum of constants selected
by individual index bits. Selecting a constant or zero uses only live
wires. All slots of the same interval reuse its origin.
-/

noncomputable section

namespace SuperlinearMcsp.TickCost

open ParityCost Router AccessKeys
open Research.B2 Research.LookupBank Wires

variable {b c a ℓ n k : ℕ}

abbrev digits (b : ℕ) := integer (2^b) b

def Addition (b c : ℕ) :=
  Prepares ((digits b).pair (digits b)) (digits b)
    (fun z ↦ field b (z.1.val + z.2.val)) c

theorem next_digit (x k : ℕ) :
    x % 2^(k+1) = x % 2^k + if x.testBit k then 2^k else 0 := by
  have he := (Nat.mod_add_div (x % (2^k*2)) (2^k)).symm
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at he
  rw [pow_succ,he,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x/2^k) with h|h <;> simp [h]

theorem selected_const (i : Word ℓ) (k z : ℕ) (j : Fin b) :
    (field b (if i.val.testBit k then z else 0)).val.testBit j.val =
      if z.testBit j.val then i.val.testBit k else false := by
  cases i.val.testBit k <;> simp [field,Nat.testBit_mod_two_pow,j.isLt]

theorem select_cost (z : ℕ) (hk : k < ℓ) :
    Prepares (digits ℓ) (digits b) (fun i ↦ field b (if i.val.testBit k then z else 0)) 0 := by
  apply Prepares.fixed
  intro n A x hc hx j
  simp only [Function.comp_apply,selected_const]
  cases z.testBit j.val
  · exact hc false
  · exact hx ⟨k,hk⟩

theorem add_fields (b x y : ℕ) :
    field b ((field b x).val + (field b y).val) = field b (x+y) :=
  Fin.ext (Nat.add_mod x y (2^b)).symm

theorem partial_origin (h : Addition b c) (offset stride : ℕ) (hk : k ≤ ℓ) :
    Prepares (digits ℓ) (digits b)
      (fun i ↦ field b (offset+i.val%2^k*stride)) (k*c) := by
  induction k with
  | zero =>
    simp only [zero_mul,pow_zero,Nat.mod_one,add_zero]
    exact Prepares.fixed fun hc _ ↦ fixed_word hc _
  | succ k ih =>
    have hp := ih (by omega)
    have hs := select_cost (b := b) (2^k*stride) (show k < ℓ from hk)
    have hu := (hp.both hs).then_do h
    rw [add_zero,← Nat.succ_mul] at hu
    convert hu using 1
    funext i
    simp only [Function.comp_apply,add_fields,next_digit,Nat.add_mul,Nat.add_assoc]
    cases i.val.testBit k <;> simp

theorem origin (h : Addition b c) (offset stride : ℕ) :
    Prepares (digits ℓ) (digits b) (fun i ↦ field b (offset+i.val*stride)) (ℓ*c) := by
  have hu := partial_origin h offset stride (le_refl ℓ)
  convert hu using 1
  funext i
  rw [Nat.mod_eq_of_lt i.isLt]

theorem interval_cost (h : Addition (a+1) c) (offset n : ℕ) :
    Addresses (digits ℓ) a n (ℓ*c+n*c) (fun i ↦ offset+i.val*n) := by
  have ho := origin (ℓ := ℓ) h offset n
  let f (z : Word (a+1)) (j : Fin n) := field (a+1) (z.val+j.val)
  have he (j : Fin n) : Prepares (digits (a+1)) (digits (a+1)) (fun v ↦ f v j) c := by
    have hg : Prepares (digits (a+1)) ((digits (a+1)).pair (digits (a+1)))
        (fun z ↦ (z,field (a+1) j.val)) 0 :=
      Prepares.fixed (fun hc hz ↦ ⟨hz,fixed_word hc _⟩)
    have hu := Prepares.prior h hg
    convert hu using 1
    funext z
    exact Fin.ext (Nat.add_mod_mod _ _ _).symm
  have ht := Prepares.many (f := f) he
  rw [Fintype.card_fin] at ht
  unfold Addresses
  convert ho.then_do ht using 1
  funext z j
  exact Fin.ext (Nat.mod_add_mod _ _ _).symm

end SuperlinearMcsp.TickCost
