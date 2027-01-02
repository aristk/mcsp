/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortValue
import SuperlinearMcsp.Transfer

/-!
# The three-stage parameters at a single length
-/

noncomputable section

namespace SuperlinearMcsp.ThreeStage

open Router Subcalls Transfer

variable {h : ℕ}

abbrev indexBits (h : ℕ) := 2 * levels h
abbrev halfBlock (h : ℕ) := 2^(h-1)
abbrev runSize (h : ℕ) := 2^h / 2^indexBits h
abbrev size (h : ℕ) := Length (indexBits h) (halfBlock h)

theorem block_eq (hh : 256 ≤ h) : halfBlock h + halfBlock h = 2^h := by
  unfold halfBlock
  rw [← Nat.mul_two, ← Nat.pow_succ,show (h - 1).succ = h by omega]

theorem size_eq (hh : 256 ≤ h) : size h = 2^wordBits h := by
  unfold size Length halfBlock indexBits wordBits
  rw [← pow_add]
  exact congrArg (fun i ↦ 2^i) (by omega)

theorem size_bound (hh : 256 ≤ h) : size h + 1 ≤ 2^(2*h) := by
  have ha := stage_room hh
  have hb : wordBits h + 1 ≤ 2*h := by unfold wordBits; omega
  rw [size_eq hh]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  rw [Nat.pow_succ]
  have := Nat.two_pow_pos (wordBits h)
  omega

theorem dimension (hh : 256 ≤ h) : 2^indexBits h * 2^indexBits h ≤ halfBlock h := by
  rw [← pow_add]
  have := stage_room hh
  exact Nat.pow_le_pow_right (by decide) (by unfold indexBits; omega)

theorem run_size (hh : 256 ≤ h) : 2 * halfBlock h / 2^indexBits h ≤ runSize h := by
  rw [two_mul,block_eq hh]

def slots (hh : 256 ≤ h) : Slots (indexBits h) (halfBlock h) (runSize h) :=
  finProdFinEquiv.trans (finCongr (by
    rw [block_eq hh]
    have := stage_room hh
    exact Nat.mul_div_cancel' (pow_dvd_pow 2 (show indexBits h ≤ h by unfold indexBits; omega))))

def toLength (hh : 256 ≤ h) : Word (wordBits h) ≃ Fin (size h) :=
  finCongr (size_eq hh).symm

def asRequest (hh : 256 ≤ h) (z : Instance (wordBits h)) : Long (indexBits h) (halfBlock h) :=
  let e := toLength hh
  relabel e ⟨z.a,z.p,e ∘ z.x,e ∘ z.y⟩

theorem good_asRequest (hh : 256 ≤ h) (z : Instance (wordBits h)) :
    Good (asRequest hh z) ↔ Routes z := by
  rw [asRequest, good_relabel]
  exact one_field (a := z.a) (p := z.p) (x := z.x) (y := z.y) (toLength hh).toEmbedding

end SuperlinearMcsp.ThreeStage
