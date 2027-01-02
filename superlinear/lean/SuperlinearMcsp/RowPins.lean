/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.TracePins
import SuperlinearMcsp.CircuitCalls

/-!
# The data already available at one recursive row

A request index consists of one fixed bank bit and an input address.
The table and the saved five-field claims consist of existing fields,
including the prescribed and missing strings.
-/

noncomputable section

namespace SuperlinearMcsp.RowPins

open ParityCost LookupRows BatchRows Records Disagreements
open Research.B2 Research.LookupBank Research.WireBuild Wires

variable {m q n h w r d : ℕ} {hm : m = 2^r} {A : Set (Table n)}

abbrev Data (h w m q : ℕ) :=
  Leaf.Call h w × BatchRows.Choice (X h w) (K h) (W w) m q

abbrev ports (h w q d : ℕ) (hm : m = 2^r) :=
  (BatchCost.input h w).pair (ChoicePorts.row h w q d hm)

variable {x : Bits n → Data h w m q}

def labels (h w : ℕ) (hw : h ≤ w) := RecordPins.labels h w hw

theorem provided (s : Layer h w m q) {hw : h ≤ w} (ha : s.addr = labels h w hw)
    (hc : Constants A) (hx : (ports h w q d hm).live A x) :
    Available A s.addr (fun b ↦ s.base (x b).1 (x b).2) := by
  rw [ha]
  refine ⟨hc,?_,?_,⟨?_,?_⟩,hc.fixed s.seed,hx.2.1.1⟩
  · intro i
    exact live_address hc
      ((live_bits (x := fun b ↦ (x b).1.a i)).mpr (hx.1.a i)) le_rfl (Nat.pow_le_pow_right (by decide) hw)
  · intro i
    exact live_address hc
      ((live_bits (x := fun b ↦ (x b).1.p i)).mpr (hx.1.p i)) le_rfl (Nat.pow_le_pow_right (by decide) hw)
  · intro i
    exact hx.1.x (s.e i).1 (s.e i).2
  · intro i
    exact hx.1.y (s.e i).1 (s.e i).2

theorem supplied (s : Layer h w m q) (hc : Constants A) (hx : (ports h w q d hm).live A x) :
    Supplied A (fun b ↦ s.lists (x b).2) :=
  ⟨⟨hc.fixed s.fixed.1,hx.2.1.2.1⟩,⟨hc.fixed s.fixed.2.1,hx.2.1.2.2.1⟩,
    ⟨hx.2.1.2.2.2.1,hc.fixed s.fixed.2.2.1⟩,⟨hx.2.1.2.2.2.2,hc.fixed s.fixed.2.2.2⟩⟩

theorem stored (s : Layer h w m q) {hw : h ≤ w} (ha : s.addr = labels h w hw)
    (hc : Constants A) (hx : (ports h w q d hm).live A x) :
    (ChoicePorts.bank m w).live A (fun b ↦ s.table (x b).1 (x b).2) := by
  have hv := provided s ha hc hx
  have hl := supplied s hc hx
  intro i j
  obtain ⟨⟨b,i⟩,rfl⟩ := s.idx.surjective i
  simp only [Setup.table,Function.comp_apply,Equiv.symm_apply_apply]
  cases b
  · fin_cases j
    · exact hl.three.r.rewire (fun l ↦ s.e.symm (i,l))
    · exact hl.four.r.rewire (fun l ↦ s.e.symm (i,l))
    all_goals exact hc.fixed 0
  · fin_cases j
    · exact hv.ha i
    · exact hv.hd.l.rewire (fun l ↦ s.e.symm (i,l))
    · exact hv.hs.l.rewire (fun l ↦ s.e.symm (i,l))
    · exact hl.one.l.rewire (fun l ↦ s.e.symm (i,l))
    · exact hl.two.l.rewire (fun l ↦ s.e.symm (i,l))

theorem saved (s : Layer h w m q) {hw : h ≤ w} (ha : s.addr = labels h w hw)
    (hc : Constants A) (hx : (ports h w q d hm).live A x) :
    (ChoicePorts.bank m w).live A (fun b ↦ s.saved (x b).1 (x b).2) := by
  have hv := provided s ha hc hx
  have hl := supplied s hc hx
  intro i j
  obtain ⟨⟨b,i⟩,rfl⟩ := s.idx.surjective i
  simp only [Setup.saved,Function.comp_apply,Equiv.symm_apply_apply]
  cases b
  · fin_cases j
    · exact hl.three.l.rewire (fun l ↦ s.e.symm (i,l))
    · exact hl.four.l.rewire (fun l ↦ s.e.symm (i,l))
    all_goals exact hc.fixed 0
  · fin_cases j
    · exact hc.fixed (s.addr i)
    · exact hv.hd.r.rewire (fun l ↦ s.e.symm (i,l))
    · exact hv.hs.r.rewire (fun l ↦ s.e.symm (i,l))
    · exact hl.one.r.rewire (fun l ↦ s.e.symm (i,l))
    · exact hl.two.r.rewire (fun l ↦ s.e.symm (i,l))

theorem marks (s : Layer h w m q) (hx : (ports h w q d hm).live A x) :
    (flags (Fin m)).live A (fun b ↦ s.marks (x b).2) := by
  intro i
  have he : (fun b ↦ decide (i ∈ s.marks (x b).2)) =
      fun b ↦ decide (s.idx.symm i ∈ (x b).2.2.1) := by
    funext b
    apply Bool.eq_iff_iff.mpr
    simp [Setup.marks]
  rw [he]
  exact hx.2.2.1 _

theorem length (h : ℕ) : rowCount h = 2^(h+1) := by
  rw [pow_succ,Nat.mul_two]

theorem addressBit (b : Bool) (x : K h) (j : Fin (h+1)) :
    (banks (2^h) (b,x)).val.testBit j.val =
      if j.val < h then x.val.testBit j.val else !b := by
  cases b
  · change (2^h + x.val).testBit j.val = _
    by_cases hj : j.val < h
    · rw [Nat.testBit_two_pow_add_gt hj,ite_eq_left hj]
    · have he : j.val = h := by omega
      rw [ite_eq_right hj,he,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow x.isLt]
  · change x.val.testBit j.val = _
    by_cases hj : j.val < h
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj,Nat.testBit_lt_two_pow (x.isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (not_lt.mp hj)))]
      rfl

theorem prefixed (hc : Constants A) {x : Bits n → K h} (hx : Ready A (Compare.bits h ∘ x))
    (b : Bool) :
    (integer (rowCount h) (h+1)).live A (fun u ↦ banks (2^h) (b,x u)) := by
  intro j
  simp only [addressBit]
  by_cases hj : j.val < h
  · simp only [hj,↓reduceIte]
    exact (live_bits.mpr hx) ⟨j.val,hj⟩
  · simp only [hj,↓reduceIte]
    exact hc _

theorem indices {x : Bits n → Data h w (rowCount h) q}
    (s : Layer h w (rowCount h) q) (hi : s.idx = banks (2^h))
    (hc : Constants A) (hx : (ports h w q d (length h)).live A x) :
    ((integer (rowCount h) (h+1)).family (Fin (rowCount h))).live A
      (fun b ↦ s.indices (x b).1 (x b).2) := by
  intro i
  obtain ⟨⟨b,i⟩,rfl⟩ := s.idx.surjective i
  simp only [Setup.indices,Function.comp_apply,Equiv.symm_apply_apply,hi]
  cases b
  · exact prefixed (x := fun u ↦ (x u).1.a i) hc (hx.1.a i) false
  · exact prefixed (x := fun u ↦ (x u).1.p i) hc (hx.1.p i) true

end SuperlinearMcsp.RowPins
