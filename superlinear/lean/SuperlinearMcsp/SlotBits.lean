/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SortPins
import SuperlinearMcsp.LookupCalls
import SuperlinearMcsp.BatchAlphabet

/-!
# The slot alphabet in the short lookup tests

One high bit indicates an empty position. One low bit distinguishes
a table row from a request, and the address lies between them.
-/

noncomputable section

namespace SuperlinearMcsp.SlotBits

open ParityCost LookupRows
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {m r w n : ℕ} {A : Set (Table n)}

def boolean : Ports Bool where
  live A x := x ∈ A
  more hx hs := hs hx

def oneBit : Bits 1 ≃ Bool where
  toFun x := x 0
  invFun v _ := v
  left_inv x := funext fun i ↦ congrArg x (Subsingleton.elim _ i)
  right_inv _ := rfl

theorem compact_boolean : Compact boolean 1 :=
  ⟨1,le_rfl,((Encodes.bits 1).rewire oneBit (Q := boolean) (fun hx ↦ hx 0)).mono (by decide)⟩

def pack (m : ℕ) : WithTop (Bool × Fin m) ≃ Slot m where
  toFun := WithTop.recTopCoe Slot.blank (fun u ↦ if u.1 then .ask u.2 else .table u.2)
  invFun
    | .table i => ↑(false,i)
    | .ask i => ↑(true,i)
    | .blank => ⊤
  left_inv x := by
    induction x using WithTop.recTopCoe
    · rfl
    · rename_i v
      rcases v with ⟨(_|_),i⟩ <;> rfl
  right_inv x := by cases x <;> rfl

def empty : Slot m → Bool
  | .blank => true
  | _ => false

def ask : Slot m → Bool
  | .ask _ => true
  | _ => false

def index (hm : m = 2^r) : Slot m → Fin m
  | .ask i | .table i => i
  | .blank => SortPins.zero hm

def ports (hm : m = 2^r) : Ports (Slot m) where
  live A x := (empty ∘ x) ∈ A ∧ (ask ∘ x) ∈ A ∧ (integer m r).live A (index hm ∘ x)
  more hx hs := ⟨hs hx.1,hs hx.2.1,(integer m r).more hx.2.2 hs⟩

theorem compact (hm : m = 2^r) : Compact (ports hm) (3*(1+r+1)+1) := by
  let d := (false,SortPins.zero hm)
  have he (v : WithTop (Bool × Fin m)) :
      empty (pack m v) = blank v ∧ ask (pack m v) = (v.untopD d).1 ∧
        index hm (pack m v) = (v.untopD d).2 := by
    induction v using WithTop.recTopCoe
    · exact ⟨rfl,rfl,rfl⟩
    · rename_i v
      rcases v with ⟨(_|_),i⟩ <;> exact ⟨rfl,rfl,rfl⟩
  apply ((compact_boolean.pair (Compact.integer hm)).marked d).rewire (pack m)
  intro n A x hx
  have ha : empty ∘ (pack m ∘ x) = blank ∘ x := funext fun b ↦ (he (x b)).1
  have hb : ask ∘ (pack m ∘ x) = Prod.fst ∘ (WithTop.untopD d ∘ x) :=
    funext fun b ↦ (he (x b)).2.1
  have hc : index hm ∘ (pack m ∘ x) = Prod.snd ∘ (WithTop.untopD d ∘ x) :=
    funext fun b ↦ (he (x b)).2.2
  change _ ∈ A ∧ _ ∈ A ∧ _
  rw [ha,hb,hc]
  exact hx

theorem shift (hm : m = 2^r) (z : Slot m) (i : ℕ) :
    (key z).testBit (i+1) =
      if i < r then (index hm z).val.testBit i else if i = r then empty z else false := by
  rw [Nat.testBit_succ]
  cases z with
  | table x | ask x =>
    simp only [key,empty,index]
    have hu : 2*x.val/2 = x.val := by omega
    have hv : (2*x.val+1)/2 = x.val := by omega
    first | rw [hu] | rw [hv]
    split
    · rfl
    · rename_i hi
      have hh := Nat.testBit_lt_two_pow
        ((x.isLt.trans_eq hm).trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hi)))
      simp [hh]
  | blank =>
    have hu : 2*m/2 = m := by omega
    simp only [key,hu,index,SortPins.zero,empty,Nat.zero_testBit]
    rw [hm,Nat.testBit_two_pow]
    by_cases h : i = r
    · simp [h]
    · simp [h,Ne.symm h]

theorem low (z : Slot m) : (key z).testBit 0 = ask z := by
  cases z <;> simp [key,ask,Nat.testBit_eq_decide_div_mod_eq]

theorem bits {hm : m = 2^r} {x : Bits n → Slot m}
    (hc : Constants A) (hx : (ports hm).live A x) (i : ℕ) :
    (fun b ↦ (key (x b)).testBit i) ∈ A := by
  cases i with
  | zero =>
    simp only [low]
    exact hx.2.1
  | succ i =>
    simp only [shift hm]
    by_cases hi : i < r
    · simp only [hi,↓reduceIte]
      exact hx.2.2 ⟨i,hi⟩
    · by_cases he : i = r
      · simp only [he,lt_self_iff_false,↓reduceIte]; exact hx.1
      · simp only [hi,he,↓reduceIte]; exact hc false

def tag (m w : ℕ) (hw : 2*m+1 ≤ 2^w) :=
  (BatchRows.short m).trans (Records.address _ _ hw)

theorem ready {hm : m = 2^r} {x : Bits n → Slot m}
    (hc : Constants A) (hx : (ports hm).live A x) (hw : 2*m+1 ≤ 2^w) :
    Ready A (tag m w hw ∘ x) := by
  intro i
  change (fun b ↦ bit (val ((key (x b)).testBit i.val))) ∈ A
  simp only [Research.WireBuild.right]
  exact bits hc hx i.val

end SuperlinearMcsp.SlotBits
