/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.IndexedColor
import SuperlinearMcsp.BundleIndex
import SuperlinearMcsp.RecordPins

/-!
# Copy indices for the bilinear coloring

The index is split into the persistent part and the three coordinates
of the color sample. The layer digit is also a coordinate of the input
of the linear map. A nonzero loop shift cannot vanish in all three
coefficients of the loop test.
-/

noncomputable section

namespace SuperlinearMcsp.ColorCoordinates

open Router ShiftLeg Color IndexedColor
open Research.WireBuild (val)

variable {n q p : ℕ}

def vec (n : ℕ) : Word n ≃ Vec n := RecordPins.addressEquiv n

theorem vec_at (x : Word n) (j : Fin n) : vec n x j = val (x.val.testBit j.val) := rfl

theorem vec_xor (x y : Word n) : vec n (ShiftLeg.xor x y) = vec n x + vec n y := by
  funext j
  simp only [Pi.add_apply,vec_at,ShiftLeg.xor,Nat.testBit_xor]
  cases x.val.testBit j.val <;> cases y.val.testBit j.val <;> decide

@[simp] theorem vec_zero (n : ℕ) : vec n 0 = 0 := by
  funext j
  simp [vec_at,val]

def one : Word 1 ≃ F2 := Equiv.refl _

theorem one_xor (x y : Word 1) : one (ShiftLeg.xor x y) = one x + one y := by
  revert x y
  decide

abbrev samples (n : ℕ) := 1 + (n+n)

def sample (n : ℕ) : Word (samples n) ≃ Omega n :=
  (addr 1 (n+n)).symm.trans (Equiv.prodCongr one
    ((addr n n).symm.trans (Equiv.prodCongr (vec n) (vec n))))

theorem split {a j : ℕ} (x y : Word (a+j)) :
    (addr a j).symm (ShiftLeg.xor x y) =
      change ((addr a j).symm x) ((addr a j).symm y) :=
  BundleIndex.split_xor rfl _ _

theorem sample_at (x : Word (samples n)) :
    sample n x = (one ((addr 1 (n+n)).symm x).1,
      vec n ((addr n n).symm ((addr 1 (n+n)).symm x).2).1,
      vec n ((addr n n).symm ((addr 1 (n+n)).symm x).2).2) := rfl

theorem sample_xor (x y : Word (samples n)) :
    sample n (ShiftLeg.xor x y) = sample n x + sample n y := by
  simp only [sample_at,split,change,vec_xor,one_xor]
  rfl

theorem sample_zero (n : ℕ) : sample n 0 = 0 := by
  have he := sample_xor (0 : Word (samples n)) 0
  rw [xor_zero] at he
  exact (add_left_cancel (a := sample n 0) ((add_zero _).trans he)).symm

def layer (x : Word q) : Layer (q+1) := fun b ↦ Fin.cons b (vec q x)

theorem layer_add (x y : Word q) (b c : F2) :
    layer (ShiftLeg.xor x y) (b+c) = layer x b + layer y c := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [layer,vec_xor]

theorem layer_zero {x : Word q} {b : F2} (h : layer x b = 0) : x = 0 ∧ b = 0 := by
  constructor
  · apply (vec q).injective
    rw [vec_zero]
    funext j
    simpa [layer] using congrFun h j.succ
  · simpa [layer] using congrFun h 0

variable (h : p = q + samples n)

def grid : Word p ≃ Word q × Omega n :=
  (BundleIndex.join h).symm.trans (Equiv.prodCongr (Equiv.refl _) (sample n))

def mask (a : Word p) : Mask n (q+1) :=
  let u := grid h a
  ⟨u.2.2.1,u.2.2.2,u.2.1,layer u.1 u.2.1⟩

theorem grid_xor (i a : Word p) :
    grid h (ShiftLeg.xor i a) = (ShiftLeg.xor (grid h i).1 (grid h a).1,
      shift (mask h a) (grid h i).2) := by
  simp only [grid,Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map,BundleIndex.split_xor,change,sample_xor]
  rfl

theorem grid_zero : grid h 0 = (0,0) := by
  simp [grid,BundleIndex.split_zero,sample_zero]

theorem admissible {a : Word p} (ha : a ≠ 0) (hr : (mask h a).r = 0)
    (hi : (mask h a).index = 0) : (mask h a).s ≠ 0 := by
  obtain ⟨hx,hb⟩ := layer_zero hi
  intro hs
  apply ha
  apply (grid h).injective
  rw [grid_zero]
  exact Prod.ext hx (Prod.ext hb (Prod.ext hr hs))

end SuperlinearMcsp.ColorCoordinates
