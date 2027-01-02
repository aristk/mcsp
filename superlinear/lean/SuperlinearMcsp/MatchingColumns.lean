/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingTags

/-!
# Four routed fields, including the canonical tags of blank slots
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open ParityCost LookupRows RoutedFields
open Disagreements (Binary)
open Research.LookupBank Research.B2 Research.WireBuild Wires
open scoped Classical

variable {m q n w r a : ℕ} {p : Collector m q} {A : Set (Table n)}

def pack (hw : 2*(m*m) ≤ 2^w) : Tag m ↪ Binary (Fin w) :=
  (tagIndex m).toEmbedding.trans (Records.address _ _ hw)

abbrev Block (m w : ℕ) := RoutedFields.Row m (Binary (Fin w))

def real (hw : 2*(m*m) ≤ 2^w) (f : Fin m → Block m w) (i : Fin m) :=
  pack hw (true,(f i).1,(f i).2.1)

theorem top (hm : m = 2^r) (hw : 2*(m*m) ≤ 2^w) (ht : r+r < w)
    (s : Finset (Fin m)) (f : Fin m → Block m w) (j : Fin q) :
    bit (place p s (real hw f) (j,⟨r+r,ht⟩)) = !decide (p s j = none) := by
  unfold place
  dsimp only
  cases h : p s j with
  | none => simp [bit]
  | some i =>
    change bit (val ((tagIndex m (true,(f i).1,(f i).2.1)).val.testBit (r+r))) = _
    rw [Research.WireBuild.right,tag_bit hm,ite_eq_right (by omega),ite_eq_right (by omega),Nat.sub_self]
    rfl

variable (hm : m = 2^r) (lt : q < m) (hw : 2*(m*m) ≤ 2^w) (ht : r+r < w)
  {s : Bits n → Finset (Fin m)} {f : Bits n → Fin m → Block m w}

def field (lt : q < m) (hw : 2*(m*m) ≤ 2^w) (p : Collector m q)
    (s : Finset (Fin m)) (f : Fin m → Block m w) (i : Fin 4) (j : Fin q × Fin w) :=
  column lt (pack hw) f (p s) j.1 i j.2

structure Available (A : Set (Table n)) (r : ℕ) (f : Bits n → Fin m → Block m w) : Prop where
  x : ∀ i, (integer m r).live A (fun b ↦ (f b i).1)
  y : ∀ i, (integer m r).live A (fun b ↦ (f b i).2.1)
  one : ∀ i, Ready A (fun b ↦ (f b i).2.2.1)
  two : ∀ i, Ready A (fun b ↦ (f b i).2.2.2.1)
  three : ∀ i, Ready A (fun b ↦ (f b i).2.2.2.2)

def scanCost (q r w : ℕ) := q*(1+2*r) + q*w*2

include hm ht in
theorem fill_tags (hc : Constants A)
    (hu : Ready A (fun b ↦ place p (s b) (real hw (f b)))) :
    Wires.Cost A (fun b ↦ field lt hw p (s b) (f b) 0) (scanCost q r w) := by
  intro B c hAB hB
  let t (b) := p (s b)
  have he (j) : (fun b ↦ !emptyAt t j b) ∈ B := by
    have H := hAB (hu (j,⟨r+r,ht⟩))
    change (fun b ↦ bit (place p (s b) (real hw (f b)) (j,⟨r+r,ht⟩))) ∈ B at H
    simp only [top hm hw ht] at H
    exact H
  obtain ⟨C,hBC,hC,_,hout⟩ := ranks hB (hc.more hAB) t he r q le_rfl
  have hc' := hc.more (hAB.trans hBC)
  have hv := hu.more (hAB.trans hBC)
  have hres : Wires.Cost C (fun b ↦ field lt hw p (s b) (f b) 0)
      (Fintype.card (Fin q × Fin w)*2) := by
    apply Wires.Cost.of_build
    rintro ⟨j,k⟩
    obtain ⟨hb,hr⟩ := hout j j.isLt
    let zero : Fin m := ⟨0,by omega⟩
    have hz : (integer m r).live C (fun _ ↦ zero) := fun _ ↦ hc' _
    have hi : (integer m r).live C (fun b ↦ RoutedFields.index lt (t b) j) :=
      fun i ↦ hr _ i.isLt
    have hd := tag_live hm hc' false hi hz hw k
    convert gate (ready (hv (j,k))) (gate (ready hb) (ready hd) (· && ·)) (· || ·) using 1
    funext b
    change bit (column lt (pack hw) (f b) (p (s b)) j 0 k) =
      (bit (place p (s b) (real hw (f b)) (j,k)) ||
        (decide (p (s b) j = none) &&
          bit (pack hw (false,RoutedFields.index lt (p (s b)) j,zero) k)))
    unfold column place
    dsimp only
    cases p (s b) j with
    | none => simp [zero,bit]
    | some i => simp [real]
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hres
  exact (hres C _ (Set.Subset.refl _) hC).keep (Set.union_subset_union_right _ hBC)
    (Nat.add_assoc ..).le

include hm ht in
theorem four_cost (hc : Constants A) (move : Moves p w a)
    (hs : (flags (Fin m)).live A s) (hf : Available A r f) (i : Fin 4) :
    Wires.Cost A (fun b ↦ field lt hw p (s b) (f b) i) (a + scanCost q r w) := by
  have h0 := move s (fun b ↦ real hw (f b)) hs
    (fun j ↦ tag_live hm hc true (hf.x j) (hf.y j) hw)
  have hle : a ≤ a + scanCost q r w := Nat.le_add_right _ _
  fin_cases i
  · exact h0.follow (fun _ h h' ↦ fill_tags hm lt hw ht (hc.more h) h')
  · convert (move s (fun b j ↦ (f b j).2.2.1) hs hf.one).mono hle using 1
    funext b j
    unfold field column place
    cases p (s b) j.1 <;> rfl
  · convert (move s (fun b j ↦ (f b j).2.2.2.1) hs hf.two).mono hle using 1
    funext b j
    unfold field column place
    cases p (s b) j.1 <;> rfl
  · convert (move s (fun b j ↦ (f b j).2.2.2.2) hs hf.three).mono hle using 1
    funext b j
    unfold field column place
    cases p (s b) j.1 <;> rfl

end SuperlinearMcsp.MatchingBatch
