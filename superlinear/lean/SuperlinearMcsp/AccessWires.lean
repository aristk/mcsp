/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AccessRelay
import SuperlinearMcsp.AccessPins
import SuperlinearMcsp.RouterApply

/-!
# Each word slice of a log entry is a free projection

The first lane is the blank flag, padded with zero bits. The other
lanes carry the four zero-extended fields. All calls see the very same
pair of address maps, even for an invalid sorting certificate.
-/

noncomputable section

namespace SuperlinearMcsp.AccessSlices

open AccessKeys Router AccessPins Padding ParityCost
open Research.B2 Research.LookupBank Wires
open scoped Classical

variable {b c H m n : ℕ} {A : Set (Table n)}

theorem flag (u : WithTop (Key b)) (j : Fin H) :
    (payload H c u none).val.testBit j.val = if j.val = 0 then blank u else false := by
  induction u using WithTop.recTopCoe
  · have hh : 1 < 2^H := Nat.one_lt_two_pow (Nat.zero_lt_of_lt j.isLt).ne'
    change (1 % 2^H).testBit j.val = if j.val = 0 then true else false
    rw [Nat.mod_eq_of_lt hh]
    by_cases hz : j.val = 0
    · simp [hz]
    · rw [ite_eq_right hz]
      exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hz)
  · change (0 : ℕ).testBit j.val = if j.val = 0 then false else false
    simp

theorem data_bit (u : WithTop (Key b)) (i : Fin 4) (k : Fin c) (j : Fin H) :
    (payload H c u (some (i,k))).val.testBit j.val =
      (part (u.untopD (nilKey b)) i).val.testBit (H*k.val+j.val) := by
  induction u using WithTop.recTopCoe
  · have hz : (part (nilKey b) i).val = 0 := by
      fin_cases i <;> simp [part,nilKey,AccessKeys.pack,field] <;> rfl
    rw [WithTop.untopD_top,hz]
    change (0:ℕ).testBit _ = _
    simp
  · exact chunk_bit _ _ _

theorem part_ready {x : Bits n → Key b} (hx : (key b).live A x) (i : Fin 4) :
    (integer (2^b) b).live A (fun v ↦ part (x v) i) := by
  fin_cases i
  · exact hx.1
  · exact hx.2.1
  · exact hx.2.2.1
  · exact hx.2.2.2

theorem ready_payload {x : Bits n → WithTop (Key b)}
    (hc : Constants A) (hx : (padded b).live A x) (i : Lane c) :
    Ready A (fun v ↦ Compare.bits H (payload H c (x v) i)) := by
  apply live_bits.mp
  intro j
  rcases i with _|⟨i,k⟩
  · simp only [flag]
    by_cases hj : j.val = 0
    · simp only [hj,↓reduceIte]
      exact hx.1
    · simp only [hj,↓reduceIte]
      exact hc false
  · simp only [data_bit]
    by_cases hi : H*k.val+j.val < b
    · exact part_ready hx.2 i ⟨_,hi⟩
    · have he (u : Key b) : (part u i).val.testBit (H*k.val+j.val) = false :=
        Nat.testBit_lt_two_pow ((part u i).isLt.trans_le (Nat.pow_le_pow_right (by decide)
          (Nat.le_of_not_gt hi)))
      simp only [he]
      exact hc false

abbrev signals (m H b : ℕ) :=
  ((SortPins.maps m H).pair (((padded b).family (Fin m)).pair ((padded b).family (Fin m))))

theorem wired (hm : m = 2^H) (i : Lane c) : Prepares (signals m H b) (RouterPins.ports H)
    (fun z ↦ request hm z.2.1 z.2.2 z.1 i) 0 := by
  subst m
  apply Prepares.fixed
  intro n A x hc hx
  constructor
  · exact fun j ↦ live_bits.mp (hx.1 j).1
  · exact fun j ↦ live_bits.mp (hx.1 j).2
  · exact fun j ↦ ready_payload hc (hx.2.1 j) i
  · exact fun j ↦ ready_payload hc (hx.2.2 j) i

variable {cap : ℕ}

theorem lane_cost (t : TwoScales.Test H cap) (hm : m = 2^H) (i : Lane c) :
    Computes (signals m H b) (fun u ↦ ∑ z, TestField.trace t.circuit
      (request hm u.2.1 u.2.2 u.1 i) z) cap := by
  have hu := (RouterPins.apply_test t).pre (wired (b := b) hm i)
  rw [zero_add] at hu
  exact hu

theorem all_lanes (t : TwoScales.Test H cap) (hm : m = 2^H) (c : ℕ) :
    Computes (signals m H b) (fun u ↦ ∏ i : Lane c, ∑ z, TestField.trace t.circuit
      (request hm u.2.1 u.2.2 u.1 i) z) ((4*c+1)*(cap+1)) := by
  rw [← lanes c]
  exact Computes.all (P := signals m H b) (a := cap)
    (F := fun i : Lane c ↦ fun u ↦ ∑ z, TestField.trace t.circuit (request hm u.2.1 u.2.2 u.1 i) z)
    (fun i ↦ lane_cost (b := b) t hm i)

theorem block_cost (t : TwoScales.Test H cap) (hm : m = 2^H) :
    Computes (signals m H b) (fun u ↦ ∏ i : Lane 16, ∑ z, TestField.trace t.circuit
      (request hm u.2.1 u.2.2 u.1 i) z) (65*(cap+1)) :=
  all_lanes t hm 16

end SuperlinearMcsp.AccessSlices
