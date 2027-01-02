/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingFamily

/-!
# Six fixed prefix bits and the cost of the single recursive batch
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open Subcalls ParityCost
open BatchRows (K W X rowCount slotsPerBank lanes)
open Research.LookupBank Research.B2 Research.WireBuild Wires
open scoped Classical

variable {h w n : ℕ}

theorem length (hh : 256 ≤ h) : slotsPerBank h = 2^(h-6) := by
  have he := lanes hh
  have hu : 2^h = 2^(h-6)*64 := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 6 ≤ h)]
    rw [pow_add]
    rfl
  omega

theorem prefix_bit (hh : 256 ≤ h) (z : SingleBatch.Block) (j : Short h) (i : Fin h) :
    (intervals hh (z,j)).val.testBit i.val =
      if i.val < h-6 then j.val.testBit i.val
      else (finProdFinEquiv z).val.testBit (i.val-(h-6)) := by
  have hj : j.val < 2^(h-6) := j.isLt.trans_eq (length hh)
  have he : (intervals hh (z,j)).val = 2^(h-6)*(finProdFinEquiv z).val+j.val := by
    change j.val + slotsPerBank h * (finProdFinEquiv z).val = _
    rw [Nat.add_comm]
    exact congrArg (fun m ↦ m*(finProdFinEquiv z).val+j.val) (length hh)
  rw [he,Nat.testBit_two_pow_mul_add _ hj]

abbrev maps (h : ℕ) := (integer (slotsPerBank h) (h-6)).family (Short h)

def localPins (h w : ℕ) : Ports (BatchRows.Instance (Short h) (W w)) where
  live A x :=
    (maps h).live A (fun b ↦ (x b).a) ∧ (maps h).live A (fun b ↦ (x b).p) ∧
    ∀ j, Ready A (fun b ↦ (x b).x j) ∧ Ready A (fun b ↦ (x b).y j)
  more hs hb := ⟨(maps h).more hs.1 hb, (maps h).more hs.2.1 hb,
    fun j ↦ ⟨(hs.2.2 j).1.more hb, (hs.2.2 j).2.more hb⟩⟩

abbrev small (h w : ℕ) := (localPins h w).family (Fin 4)
abbrev ports (h w d : ℕ) := (BatchCost.input h w).family (Count d)

theorem prefixed (hh : 256 ≤ h) {A : Set (Table n)} (hc : Constants A)
    (z : SingleBatch.Block) (j : Bits n → Short h)
    (hj : (integer (slotsPerBank h) (h-6)).live A j) :
    Ready A (fun b ↦ Compare.bits h (intervals hh (z,j b))) := by
  apply live_bits.mp
  intro i
  simp only [prefix_bit hh]
  by_cases hi : i.val < h-6
  · simp only [hi,↓reduceIte]
    exact hj ⟨i.val,hi⟩
  · simp only [hi,↓reduceIte]
    exact hc _

theorem wired (hh : 256 ≤ h) (w d : ℕ) :
    Prepares ((small h w).family (Count (d+1))) (ports h w d) (child (group d) (intervals hh)) 0 := by
  apply Prepares.fixed
  intro n A x hc hx i
  let c (z : SingleBatch.Block) (b : Bits n) := x b (group d (i,z.1)) z.2
  have ht (z : SingleBatch.Block) : (localPins h w).live A (c z) :=
    hx (group d (i,z.1)) z.2
  constructor
  · intro l
    let l' := (intervals hh).symm l
    exact prefixed hh hc l'.1 (fun b ↦ (c l'.1 b).a l'.2) ((ht l'.1).1 l'.2)
  · intro l
    let l' := (intervals hh).symm l
    exact prefixed hh hc l'.1 (fun b ↦ (c l'.1 b).p l'.2) ((ht l'.1).2.1 l'.2)
  · intro l
    exact ((ht ((intervals hh).symm l).1).2.2 _).1
  · intro l
    exact ((ht ((intervals hh).symm l).1).2.2 _).2

def budget (h w a : ℕ) : ℕ → ℕ
  | 0 => 27 * 2^h * w * h^2
  | d+1 => 16^(d+1)*a + budget h w a d

set_option exponentiation.threshold 300

variable {a : ℕ} (D : Config h w) (F : Splice.Pair (X h w) → ZMod 2)

def Costs (a : ℕ) :=
  ∀ x, Cost (BatchCost.input h w) (small h w) ((D.layer x).row F) a

set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

theorem build (hc : Costs D F a) (d : ℕ) (s : Lists h w d) :
    Computes (ports h w d) (D.run F d s) (budget h w a d) := by
  have := D.hh
  have := D.hw
  induction d with
  | zero =>
    rw [budget]
    exact (BatchCost.leaf (by omega : 1 ≤ h) (by omega : h ≤ w)).congr (by intro u; rw [Config.run])
  | succ d ih =>
    rw [budget]
    have ht := ih (fun i ↦ s i.succ)
    have hw := wired D.hh w d
    have hg := cost_step (Nat.one_le_pow _ _ (by decide)) (hc (s 0)) hw ht
    exact hg.congr (by intro c; rw [Config.run])

theorem estimate (hh : 2 ≤ h) {C : ℕ} (hc : 27 ≤ C) (S w : ℕ) :
    15 * budget h w (C * (S + 2^h*w)) (SingleBatch.levels h) ≤
      31*C*SingleBatch.batch h*(S + 2^h*w) := by
  have eq : 31*C*SingleBatch.batch h*(S + 2^h*w) =
      31 * (C * (S + 2^h*w)) * SingleBatch.batch h := by ac_rfl
  rw [eq]
  apply SingleBatch.total hh
  · rw [budget,Nat.mul_assoc 27]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hc (Nat.le_add_left _ _))
  · intro i _
    rw [budget,Nat.mul_comm (16^_)]

end SuperlinearMcsp.MatchingBatch
