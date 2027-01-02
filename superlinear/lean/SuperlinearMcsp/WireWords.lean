/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Encodes
import SuperlinearMcsp.RecordPins
import SuperlinearMcsp.Compare

/-!
# Fixed-width integer fields and their primary bits
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {N h n m w : ℕ} {A : Set (Table n)}

def integer (N h : ℕ) : Ports (Fin N) where
  live A x := ∀ j : Fin h, (fun b ↦ (x b).val.testBit j.val) ∈ A
  more hx hs := fun j ↦ hs (hx j)

def binary (w : ℕ) : Ports (Fin w → ZMod 2) where
  live := Ready
  more hx h := hx.more h

theorem Encodes.bits (w : ℕ) : Encodes (wires w) w 0 := by
  refine ⟨⟨id,id,fun _ ↦ rfl⟩,Prepares.free (fun h ↦ h),?_⟩
  intro n A x _
  convert constant (A := A) true using 1
  funext b
  exact decide_eq_true rfl

def bitEquiv (w : ℕ) : Bits w ≃ (Fin w → ZMod 2) where
  toFun x := val ∘ x
  invFun x := bit ∘ x
  left_inv _ := funext (fun _ ↦ Research.WireBuild.right _)
  right_inv _ := funext (fun _ ↦ Research.WireBuild.left _)

theorem Encodes.binary (w : ℕ) : Encodes (ParityCost.binary w) w 0 := by
  apply (Encodes.bits w).rewire (bitEquiv w)
  intro n A x hx j
  change (fun b ↦ bit (val (x b j))) ∈ A
  simpa only [Research.WireBuild.right] using hx j

theorem live_bits {x : Bits n → Fin (2^h)} :
    (integer (2^h) h).live A x ↔ Ready A (Compare.bits h ∘ x) := by
  change _ ↔ ∀ i : Fin h, (fun b ↦ bit (val ((x b).val.testBit i.val))) ∈ A
  simp only [Research.WireBuild.right]
  rfl

theorem Encodes.integer {N h : ℕ} (hn : N = 2^h) :
    Encodes (ParityCost.integer N h) h 0 := by
  subst N
  apply (Encodes.binary h).rewire (RecordPins.addressEquiv h).symm
  intro n A x hx
  rw [live_bits]
  change Ready A (RecordPins.addressEquiv h ∘ ((RecordPins.addressEquiv h).symm ∘ x))
  rw [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp]
  exact hx

theorem fixed_word (hc : Constants A) (x : Fin N) :
    (integer N h).live A (fun _ ↦ x) := fun j ↦ hc (x.val.testBit j.val)

theorem live_congr {x : Bits n → Fin N} (he : N = m) (hx : (integer N h).live A x) :
    (integer m h).live A (finCongr he ∘ x) := fun j ↦ hx j

theorem live_address {x : Bits n → Fin N} (hc : Constants A) (hx : (integer N h).live A x)
    (hn : N ≤ 2^h) (hw : N ≤ 2^w) :
    Ready A (Records.address N w hw ∘ x) := by
  intro j
  change (fun b ↦ bit (val ((x b).val.testBit j.val))) ∈ A
  simp only [Research.WireBuild.right]
  by_cases hj : j.val < h
  · exact hx ⟨j.val,hj⟩
  · have hh (b) := Nat.testBit_lt_two_pow
      ((x b).isLt.trans_le (hn.trans (Nat.pow_le_pow_right (by decide) (not_lt.mp hj))))
    simp only [hh]
    exact hc false

end SuperlinearMcsp.ParityCost
