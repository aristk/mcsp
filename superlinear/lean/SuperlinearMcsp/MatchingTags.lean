/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingGuesses

/-!
# Two-address tags and a single scan giving every blank its rank
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open Finset ParityCost LookupRows RoutedFields
open DirectMatching (blanks rank)
open BatchRows (K W X rowCount slotsPerBank)
open Research.LookupBank Research.B2 Research.WireBuild Wires
open scoped Classical

variable {h w m n q r : ℕ} {A : Set (Table n)}

theorem tag_bit (hm : m = 2^r) (b : Bool) (x y : Fin m) (i : ℕ) :
    (tagIndex m (b,x,y)).val.testBit i =
      if i < r then y.val.testBit i else
        if i < r+r then x.val.testBit (i-r) else (bitIndex b).val.testBit (i-(r+r)) := by
  have hy : y.val < 2^r := y.isLt.trans_eq hm
  have hl : 2^r*x.val + y.val < 2^(r+r) := by
    rw [pow_add, ← hm, Nat.add_comm]
    exact (finProdFinEquiv (x,y)).isLt
  have he : (tagIndex m (b,x,y)).val =
      2^(r+r) * (bitIndex b).val + (2^r*x.val+y.val) := by
    change y.val + m*x.val + m*m*(bitIndex b).val = _
    rw [pow_add, ← hm]
    ac_rfl
  rw [he,Nat.testBit_two_pow_mul_add _ hl,Nat.testBit_two_pow_mul_add _ hy]
  split_ifs <;> first | rfl | omega

theorem tag_live (hm : m = 2^r) (hc : Constants A) (b : Bool)
    {x y : Bits n → Fin m} (hx : (integer m r).live A x) (hy : (integer m r).live A y)
    (hw : 2*(m*m) ≤ 2^w) :
    Ready A (fun u ↦ Records.address _ w hw (tagIndex m (b,x u,y u))) := by
  intro i
  change (fun u ↦ bit (val ((tagIndex m (b,x u,y u)).val.testBit i.val))) ∈ A
  simp only [Research.WireBuild.right,tag_bit hm]
  by_cases hi : i.val < r
  · simp only [hi,↓reduceIte]
    exact hy ⟨_,hi⟩
  · simp only [hi,↓reduceIte]
    by_cases hj : i.val < r+r
    · simp only [hj,↓reduceIte]
      exact hx ⟨i.val-r,by omega⟩
    · simp only [hj,↓reduceIte]
      exact hc _

def before (t : Places m q) (l : ℕ) := ((blanks t).filter (fun j ↦ j.val < l)).card

theorem before_zero (t : Places m q) : before t 0 = 0 := by simp [before]

theorem before_step (t : Places m q) (j : Fin q) :
    before t (j.val+1) = before t j.val + (decide (t j = none)).toNat := by
  have he : (blanks t).filter (fun i ↦ i.val < j.val+1) =
      if t j = none then insert j ((blanks t).filter (fun i ↦ i.val < j.val))
      else (blanks t).filter (fun i ↦ i.val < j.val) := by
    ext i
    by_cases hij : i = j
    · subst i
      by_cases hj : t j = none <;> simp [DirectMatching.mem_blanks,hj]
    · split <;> simp [hij] <;> omega
  unfold before
  rw [he]
  split <;> rename_i hj
  · rw [card_insert_of_notMem (by simp)]
    simp [hj]
  · simp [hj]

def emptyAt (t : Bits n → Places m q) (i : Fin q) : Table n :=
  fun b ↦ decide (t b i = none)

/-- The scan retains the count *before* each slot. A negation and a ripple
increment by one bit suffice, including on inputs rejected later. -/
theorem ranks {c : ℕ} (hs : Store A c) (hc : Constants A)
    (t : Bits n → Places m q) (ht : ∀ i, (fun b ↦ !emptyAt t i b) ∈ A)
    (r l : ℕ) (hl : l ≤ q) :
    ∃ B, A ⊆ B ∧ Store B (c + l*(1+2*r)) ∧ Shown B (fun b ↦ before (t b) l) r ∧
      ∀ i : Fin q, i.val < l → emptyAt t i ∈ B ∧ Shown B (fun b ↦ rank (t b) i) r := by
  induction l with
  | zero =>
    refine ⟨A,Set.Subset.refl _,by simpa,?_,fun i hi ↦ by omega⟩
    intro i _
    simp only [before_zero,Nat.zero_testBit]
    exact hc false
  | succ l ih =>
    let j : Fin q := ⟨l,hl⟩
    obtain ⟨B,hAB,hB,hcur,hprev⟩ := ih (by omega)
    have hC : Store (insert (emptyAt t j) B) (c+l*(1+2*r)+1) := by
      convert hB.gate (fun b _ ↦ !b) (hAB (ht j)) (hAB (hc false)) using 1
      simp only [Bool.not_not]
    have hBC : B ⊆ insert (emptyAt t j) B := Set.subset_insert _ _
    have hcur' : Shown (insert (emptyAt t j) B) (fun b ↦ before (t b) l) r :=
      fun i hi ↦ hBC (hcur i hi)
    obtain ⟨D,hCD,hD,hout⟩ := increment (u := emptyAt t j) hC hcur' (Or.inl rfl)
    have hBD := hBC.trans hCD
    refine ⟨D,hAB.trans hBD,hD.keep (Set.Subset.refl _) (by rw [Nat.succ_mul l]; omega),?_,?_⟩
    · have he (b) : before (t b) (l+1) = before (t b) l + (emptyAt t j b).toNat :=
        before_step (t b) j
      simp only [he]
      exact hout
    · intro i hi
      by_cases hij : i = j
      · subst i
        exact ⟨hCD (Or.inl rfl),fun k hk ↦ hBD (hcur k hk)⟩
      · have : i.val ≠ l := fun he ↦ hij (Fin.ext he)
        obtain ⟨h₁,h₂⟩ := hprev i (by omega)
        exact ⟨hBD h₁,fun k hk ↦ hBD (h₂ k hk)⟩

end SuperlinearMcsp.MatchingBatch
