/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CarryPins
import SuperlinearMcsp.SlotGroups
import SuperlinearMcsp.SlotOrder
import SuperlinearMcsp.PrefixBits

/-!
# The local predicate and both outgoing bundles of the short lookup
-/

noncomputable section

namespace SuperlinearMcsp.TracePins

open ParityCost LookupRows ChoicePorts
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {m r k d w n h : ℕ} {hm : m = 2^r} {A : Set (Table n)}

def localCost (k d r : ℕ) := k*(4*d+4*(r+2)+1) + (k+1)*(2*r+5+1) + 1

theorem checks (w : ℕ) (hm : m = 2^r) (hk : k = 2^d) :
    Checks (trace k d w hm) Local (localCost k d r) := by
  have ha : Prepares (trace k d w hm) (certificate k d hm) Prod.fst 0 :=
    Prepares.free (fun hx ↦ hx.1)
  have hg : Prepares (trace k d w hm) ((SlotBits.ports hm).family (Fin k))
      (fun z ↦ z.1.rows) 0 :=
    Prepares.free (fun hx i ↦ (hx.1 i).2.2)
  exact ((SlotBits.adjacent hm hk).free ha).and ((SlotBits.groups hm k).free hg)

abbrev Calls (k w : ℕ) := Fin 8 → Subcalls.Call (Fin k) (Fin w → ZMod 2)

def supply (k d w : ℕ) : Ports (Calls k w) where
  live A x := ∀ j i,
    (integer k d).live A (fun b ↦ (x b j).a i) ∧ (integer k d).live A (fun b ↦ (x b j).p i) ∧
    Ready A (fun b ↦ (x b j).x i) ∧ Ready A (fun b ↦ (x b j).y i)
  more hx hs := fun j i ↦ ⟨(integer _ _).more (hx j i).1 hs,
    (integer _ _).more (hx j i).2.1 hs,(hx j i).2.2.1.more hs,(hx j i).2.2.2.more hs⟩

theorem shortened (h w : ℕ) :
    Prepares (supply (BatchRows.slotsPerBank h+BatchRows.slotsPerBank h) (h-5) w)
      (BatchCost.small h w) id 0 := by
  apply Prepares.free
  intro n A x hx j
  constructor
  · intro i l
    change (fun b ↦ bit (val (((x b j).a i).val.testBit l.val))) ∈ A
    simp only [Research.WireBuild.right]
    exact (hx j i).1 l
  · intro i l
    change (fun b ↦ bit (val (((x b j).p i).val.testBit l.val))) ∈ A
    simp only [Research.WireBuild.right]
    exact (hx j i).2.1 l
  · exact fun i ↦ (hx j i).2.2.1
  · exact fun i ↦ (hx j i).2.2.2

theorem rear (k d w : ℕ) (hm : m = 2^r) :
    Prepares (trace k d w hm) (supply k d w) back (k*(25*w)) := by
  let z := trace k d w hm
  let P := ((SlotBits.ports hm).family (Fin k)).pair (bank k w)
  have he : Prepares z P (fun u ↦ (u.1.rows,u.2.1)) 0 :=
    Prepares.free (fun hx ↦ ⟨fun i ↦ (hx.1 i).2.2,hx.2.1⟩)
  have ht := ((CarryPins.prepare hm k w).prior he).keep
  have hw : Prepares (z.pair (bank k w)) (supply k d w) (fun u j ↦
      if h : j.val < 5 then field u.1.1.p u.1.1.a u.2 u.1.2.2 ⟨j.val,h⟩
      else Subcalls.pad _ 0) 0 := by
    apply Prepares.fixed
    intro n A x hc hx j i
    by_cases hj : j.val < 5
    · simp only [Function.comp_apply,dite_eq_left hj]
      exact ⟨(hx.1.1 i).2.1,(hx.1.1 i).1,hx.2 i _,hx.1.2.2 i _⟩
    · simp only [Function.comp_apply,dite_eq_right hj]
      exact ⟨fixed_word hc i,fixed_word hc i,hc.fixed 0,hc.fixed 0⟩
  exact ht.after hw

variable {z : Bits n → Trace m k (Fin w → ZMod 2)}
  {x : Bits n → Fin k → Slot m} {B : Bits n → Fin m → CarryPins.Row w}

theorem forward (hc : Constants A) (hz : (trace k d w hm).live A z)
    (hw : 2*m+1 ≤ 2^w) (ht : ∀ i, Ready A (fun b ↦ SlotBits.tag m w hw (x b i)))
    (hs : (bank k w).live A (fun b ↦ send (B b) ∘ x b)) :
    (supply k d w).live A (fun b ↦ ahead (SlotBits.tag m w hw) (x b) (B b) (z b)) := by
  intro j i
  by_cases hj : j.val < 5
  · simp only [ahead,dite_eq_left hj]
    exact ⟨(hz.1 i).1,(hz.1 i).2.1,hs i _,hz.2.1 i _⟩
  · by_cases he : j.val = 5
    · simp only [ahead,dite_eq_right hj,ite_eq_left he]
      exact ⟨(hz.1 i).1,(hz.1 i).2.1,ht i,SlotBits.ready hc (hz.1 i).2.2 hw⟩
    · simp only [ahead,dite_eq_right hj,ite_eq_right he]
      exact ⟨fixed_word hc i,fixed_word hc i,hc.fixed 0,hc.fixed 0⟩

end SuperlinearMcsp.TracePins
