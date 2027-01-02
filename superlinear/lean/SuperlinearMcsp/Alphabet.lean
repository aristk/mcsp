/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BinaryRelation
import SuperlinearMcsp.RoundMasks

/-!
# The word alphabet and the address maps fit the few-error bound

The alphabet restriction applies only to the left data. The spellings
of addresses use the least significant bits of the padded word.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Neighbors Splice Disagreements
open scoped Classical

variable {X K W : Type} [Fintype K]

def allowed (e : X ≃ K × W) (L : Finset (Binary W)) :=
  Finset.univ.image (fun a : K → ↥L ↦ fun x ↦ (a (e x).1).val (e x).2)

theorem mem_allowed {e : X ≃ K × W} {L : Finset (Binary W)} {v : Cube X} :
    v ∈ allowed e L ↔ ∀ i, split e v i ∈ L := by
  constructor
  · intro h i
    obtain ⟨a, _, rfl⟩ := mem_image.mp h
    have he : split e (fun x ↦ (a (e x).1).val (e x).2) i = (a i).val := by
      funext j
      simp [split]
    rw [he]
    exact (a i).property
  · intro h
    refine mem_image.mpr ⟨(fun i ↦ ⟨split e v i,h i⟩),mem_univ _,?_⟩
    funext x
    simp [split]

theorem allowed_size (e : X ≃ K × W) (L : Finset (Binary W)) :
    (allowed e L).card ≤ L.card ^ Fintype.card K := by
  refine card_image_le.trans ?_
  simp

set_option exponentiation.threshold 300

variable {h k w : ℕ}

def address (k w : ℕ) (hk : k ≤ 2 ^ w) : Fin k ↪ Binary (Fin w) where
  toFun i j := Research.WireBuild.val (i.val.testBit j.val)
  inj' := by
    intro i j he
    have hi : i.val < 2 ^ w := i.isLt.trans_le hk
    have hj : j.val < 2 ^ w := j.isLt.trans_le hk
    apply Fin.ext
    rw [← Nat.mod_eq_of_lt hi, ← Nat.mod_eq_of_lt hj]
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hr : r < w
    · have hbit := congrArg Research.WireBuild.bit (congrFun he ⟨r, hr⟩)
      simpa [Research.WireBuild.right, hr] using hbit
    · simp [hr]

theorem alphabet_bounds (hh : 1 ≤ h) (hk : k = 2 ^ h) (hw : 2 ^ 267 * h ≤ w)
    {L : Finset (Binary (Fin w))} (hL : L.card ≤ 2 ^ (5*h)) :
    2 ^ 264 ≤ k*w ∧ k ≤ 2 ^ w ∧
    (allowed (BinaryRelation.layout k w) L).card ≤ 2 ^ allowance (k*w) ∧
    Fintype.card (Fin k → Fin k) ≤ 2 ^ allowance (k*w) := by
  have hpos : 0 < k := hk ▸ Nat.two_pow_pos _
  have hn : w ≤ k*w := Nat.le_mul_of_pos_left w hpos
  have hlo : (5*h)*k ≤ allowance (k*w) := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 264)).mpr
    rw [mul_comm (5*h) k, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨by omega, hk.le.trans (Nat.pow_le_pow_right (by decide) (by omega)), ?_, ?_⟩
  · refine (allowed_size ..).trans ?_
    rw [Fintype.card_fin]
    refine (Nat.pow_le_pow_left hL k).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) hlo
  · rw [Fintype.card_fun, Fintype.card_fin]
    calc
      k ^ k = (2 ^ h) ^ k := congrArg (· ^ k) hk
      _ = 2 ^ (h*k) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_right k (by omega : h ≤ 5*h)).trans hlo)

end SuperlinearMcsp.Records
