/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BatchCost

/-!
# Five constant address bits for the concatenated calls

Numbering slots in row-major order makes the low h−5 bits the exact
address of the short call. The other five bits are primary constants.
-/

noncomputable section

namespace SuperlinearMcsp.BatchCost

open ParityCost BatchRows Subcalls Disagreements
open Research.LookupBank Research.B2 Research.WireBuild Wires

variable {h w n : ℕ}

abbrev Short (h : ℕ) := Fin (slotsPerBank h + slotsPerBank h)

def shortBits (j : Short h) (i : Fin (h-5)) := val (j.val.testBit i.val)

theorem short_length (hh : 256 ≤ h) :
    slotsPerBank h + slotsPerBank h = 2^(h-5) := by
  have he := lanes hh
  have hu : 2^h = 2^(h-5)*32 := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 5 ≤ h)]
    rw [pow_add]
    rfl
  omega

theorem prefix_bit (hh : 256 ≤ h) (z : Fin 4 × Fin 8) (j : Short h) (i : Fin h) :
    (routing hh (z,j)).val.testBit i.val =
      if i.val < h-5 then j.val.testBit i.val
      else (finProdFinEquiv z).val.testBit (i.val-(h-5)) := by
  have hj : j.val < 2^(h-5) := j.isLt.trans_eq (short_length hh)
  have he : (routing hh (z,j)).val = 2^(h-5)*(finProdFinEquiv z).val+j.val := by
    change j.val + (slotsPerBank h + slotsPerBank h)*(finProdFinEquiv z).val = _
    rw [Nat.add_comm]
    exact congrArg (fun m ↦ m*(finProdFinEquiv z).val+j.val) (short_length hh)
  rw [he,Nat.testBit_two_pow_mul_add _ hj]

variable {A : Set (Table n)}

theorem prefixed (hh : 256 ≤ h) (hc : Constants A) (z : Fin 4 × Fin 8)
    (j : Bits n → Short h) (hj : Ready A (shortBits ∘ j)) :
    Ready A (fun b ↦ Compare.bits h (routing hh (z,j b))) := by
  intro i
  by_cases hi : i.val < h-5
  · have he : encoded (fun b ↦ Compare.bits h (routing hh (z,j b))) i =
        encoded (shortBits ∘ j) ⟨i.val,hi⟩ := by
      funext b
      simp only [encoded,Compare.bits,prefix_bit hh,ite_eq_left hi,
        Function.comp_apply,shortBits]
    rw [he]
    exact hj _
  · let t := (finProdFinEquiv z).val.testBit (i.val-(h-5))
    have he : encoded (fun b ↦ Compare.bits h (routing hh (z,j b))) i = fun _ ↦ t := by
      funext b
      simp only [encoded,Compare.bits,prefix_bit hh,ite_eq_right hi,Research.WireBuild.right,t]
    rw [he]
    exact hc t

structure ShortLive (A : Set (Table n)) (c : Bits n → Instance (Short h) (W w)) : Prop where
  a : ∀ i, Ready A (fun b ↦ shortBits ((c b).a i))
  p : ∀ i, Ready A (fun b ↦ shortBits ((c b).p i))
  x : ∀ i, Ready A (fun b ↦ (c b).x i)
  y : ∀ i, Ready A (fun b ↦ (c b).y i)

def localPins (h w : ℕ) : Ports (Instance (Short h) (W w)) where
  live := ShortLive
  more hs hb := ⟨fun i ↦ (hs.a i).more hb,fun i ↦ (hs.p i).more hb,
    fun i ↦ (hs.x i).more hb,fun i ↦ (hs.y i).more hb⟩

abbrev small (h w : ℕ) := (localPins h w).family (Fin 8)

theorem wired (hh : 256 ≤ h) (w : ℕ) : Wired (small h w) (routing hh) := by
  intro d n A j x hx hs
  let B := insert (fun _ ↦ true) (insert (fun _ ↦ false) A)
  have hab : A ⊆ B := fun _ h' ↦ Or.inr (Or.inr h')
  have hc : Constants B := by
    rintro (_|_)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  refine ⟨B,hab,(hs.constant false).constant true,?_⟩
  intro i
  let c (z : Fin 4 × Fin 8) (b : Bits n) := x b (group d (i,z.1)) z.2
  have h (z : Fin 4 × Fin 8) : ShortLive B (c z) :=
    (localPins h w).more (hx (group d (i,z.1)) z.2) hab
  constructor
  · intro l
    let l' := (routing hh).symm l
    exact prefixed hh hc l'.1 (fun b ↦ (c l'.1 b).a l'.2) ((h l'.1).a l'.2)
  · intro l
    let l' := (routing hh).symm l
    exact prefixed hh hc l'.1 (fun b ↦ (c l'.1 b).p l'.2) ((h l'.1).p l'.2)
  · intro l
    exact (h ((routing hh).symm l).1).x _
  · intro l
    exact (h ((routing hh).symm l).1).y _

end SuperlinearMcsp.BatchCost
