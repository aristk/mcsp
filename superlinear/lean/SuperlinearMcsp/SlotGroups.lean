/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SlotBits
import SuperlinearMcsp.LeafCost

/-!
# Neighbor checks for table entries and their requests

Use a virtual blank just outside each end. This covers the empty list
and ensures that neither end can hide an unmatched record.
-/

noncomputable section

namespace SuperlinearMcsp.SlotBits

open ParityCost LookupRows
open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {m r k : ℕ}

def compatible (x y : Slot m) := ∀ a,
  (x = .table a → y = .ask a) ∧ (y = .ask a → x = .table a ∨ x = .ask a)

theorem compatible_iff (hm : m = 2^r) (x y : Slot m) :
    compatible x y ↔
      (empty x = true ∨ ask x = true ∨ ask y = true) ∧
      (ask y = true → empty x = false ∧ index hm x = index hm y) := by
  cases x <;> cases y <;> simp [compatible,empty,ask,index,eq_comm]
  constructor
  · exact fun h ↦ (h _).2 rfl
  · rintro rfl a; exact ⟨id,id⟩

theorem check_pair (hm : m = 2^r) :
    Checks ((ports hm).pair (ports hm)) (fun z ↦ compatible z.1 z.2) (2*r+5) := by
  subst m
  intro n A x hx
  let a := fun b ↦ index (r := r) rfl (x b).1
  let b := fun u ↦ index (r := r) rfl (x u).2
  have ha : Ready A (RecordPins.addressEquiv r ∘ a) := live_bits.mp hx.1.2.2
  have hb : Ready A (RecordPins.addressEquiv r ∘ b) := live_bits.mp hx.2.2.2
  have he := Leaf.compare_all ha hb
  rw [Fintype.card_fin] at he
  have hl := gate (Research.WireBuild.ready hx.1.1) (gate (Research.WireBuild.ready hx.1.2.1) (Research.WireBuild.ready hx.2.2.1)
    (· || ·)) (· || ·)
  have hr := gate (Research.WireBuild.ready hx.2.2.1) (gate (Research.WireBuild.ready hx.1.1) he
    (fun z t ↦ !z && t)) (fun z t ↦ !z || t)
  have hh := gate hl hr (· && ·)
  convert Build_mono hh (by omega : 0+(0+0+1)+1+(0+(0+r*2+1)+1)+1 ≤ 2*r+5) using 1
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,compatible_iff (r := r) rfl,Function.comp_apply,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Equiv.apply_eq_iff_eq,a,b]
  cases ask (x u).2 <;> simp

def leftAt (y : Fin k → Slot m) (i : Fin (k+1)) :=
  if h : 0 < i.val then y ⟨i.val-1,by omega⟩ else Slot.blank

def rightAt (y : Fin k → Slot m) (i : Fin (k+1)) :=
  if h : i.val < k then y ⟨i.val,h⟩ else Slot.blank

theorem boundary (y : Fin k → Slot m) :
    (∀ i, compatible (leftAt y i) (rightAt y i)) ↔ Groups y := by
  constructor
  · intro h i a
    constructor
    · intro hi
      have hl : leftAt y i.succ = y i := by
        simp [leftAt]
      have ht := (h i.succ a).1 (hl.trans hi)
      unfold rightAt at ht
      split at ht
      · exact ⟨_,rfl,ht⟩
      · contradiction
    · intro hi
      have hr : rightAt y i.castSucc = y i := by
        simp [rightAt]
      have ht := (h i.castSucc a).2 (hr.trans hi)
      unfold leftAt at ht
      split at ht
      · rename_i hpos
        exact ⟨_,Nat.sub_add_cancel hpos,ht⟩
      · simp at ht
  · intro h i a
    constructor
    · intro hx
      unfold leftAt at hx
      split at hx
      · obtain ⟨j,hj,hk⟩ := (h _ a).1 hx
        change i.val-1+1 = j.val at hj
        have hji : j.val = i.val := by omega
        rw [rightAt,dite_eq_left (show i.val < k by omega),← hk]
        exact congrArg y (Fin.ext hji.symm)
      · contradiction
    · intro hx
      unfold rightAt at hx
      split at hx
      · obtain ⟨j,hj,hk⟩ := (h _ a).2 hx
        change j.val+1 = i.val at hj
        rw [leftAt,dite_eq_left (show 0 < i.val by omega),
          show (⟨i.val-1,by omega⟩ : Fin k) = j from Fin.ext (by change i.val-1 = j.val; omega)]
        exact hk
      · contradiction

theorem fixed {n : ℕ} {A : Set (Table n)} (hc : Constants A) (hm : m = 2^r) (z : Slot m) :
    (ports hm).live A (fun _ ↦ z) :=
  ⟨hc _,hc _,fixed_word hc _⟩

theorem groups (hm : m = 2^r) (k : ℕ) :
    Checks ((ports hm).family (Fin k)) Groups ((k+1)*(2*r+5+1)) := by
  have hc (i : Fin (k+1)) : Checks ((ports hm).family (Fin k))
      (fun y ↦ compatible (leftAt y i) (rightAt y i)) (2*r+5) := by
    have hu : Prepares ((ports hm).family (Fin k)) ((ports hm).pair (ports hm))
        (fun y ↦ (leftAt y i,rightAt y i)) 0 := by
      apply Prepares.fixed
      intro n A x ht hx
      constructor
      · change (ports hm).live A (fun b ↦ leftAt (x b) i)
        unfold leftAt
        split
        · exact hx _
        · exact fixed ht hm _
      · change (ports hm).live A (fun b ↦ rightAt (x b) i)
        unfold rightAt
        split
        · exact hx _
        · exact fixed ht hm _
    exact (check_pair hm).free hu
  have ht := Checks.all hc
  rw [Fintype.card_fin] at ht
  exact ht.congr (fun y ↦ boundary y)

end SuperlinearMcsp.SlotBits
