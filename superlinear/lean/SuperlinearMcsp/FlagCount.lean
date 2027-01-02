/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MoveWords
import SuperlinearMcsp.PrepareBlocks

/-!
# Counting the selected flags

A ripple increment uses an XOR and a carry gate at each bit. Each carry
wire is shared by the next output bit and the next carry gate.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires Finset
open scoped Classical

variable {n w j k : ℕ} {A : Set (Table n)}

theorem incr_low (x : ℕ) (u : Bool) :
    (x+u.toNat).testBit 0 = (x.testBit 0 ^^ u) := by
  cases u <;> simp [Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem incr_carry (x : ℕ) (u : Bool) :
    (x+u.toNat)/2 = x/2 + (x.testBit 0 && u).toNat := by
  cases u <;> simp [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x%2 = 1 <;> simp [h] <;> omega

def Shown (A : Set (Table n)) (x : Bits n → ℕ) (w : ℕ) :=
  ∀ i < w, (fun b ↦ (x b).testBit i) ∈ A

theorem increment {x : Bits n → ℕ} {u : Table n}
    (hs : Store A j) (hx : Shown A x w) (hu : u ∈ A) :
    ∃ B, A ⊆ B ∧ Store B (j+2*w) ∧ Shown B (fun b ↦ x b + (u b).toNat) w := by
  induction w generalizing A j x u with
  | zero => exact ⟨A,Set.Subset.refl _,by simpa,fun _ hi ↦ by omega⟩
  | succ w ih =>
    let a : Table n := fun b ↦ (x b).testBit 0
    let l : Table n := fun b ↦ a b ^^ u b
    let c : Table n := fun b ↦ a b && u b
    let D := insert c (insert l A)
    have ha : a ∈ A := hx 0 (by omega)
    have ht : Store D (j+1+1) :=
      (hs.gate (· ^^ ·) ha hu).gate (· && ·) (Or.inr ha) (Or.inr hu)
    have hD : A ⊆ D := fun _ h ↦ Or.inr (Or.inr h)
    have hr : Shown D (fun b ↦ x b / 2) w := by
      intro i hi
      simp only [← Nat.testBit_succ]
      exact hD (hx _ (by omega))
    obtain ⟨B,hDB,hB,hout⟩ := ih ht hr (u := c) (Or.inl rfl)
    refine ⟨B,hD.trans hDB,hB.keep (Set.Subset.refl _) (by omega),?_⟩
    rintro (_|i) hi
    · simp only [incr_low]
      exact hDB (Or.inr (Or.inl rfl))
    · simp only [Nat.testBit_succ,incr_carry]
      exact hout i (by omega)

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem counted {s : Bits n → Finset I} (hs : Store A j) (hc : Constants A)
    (hu : (flags I).live A s) (w : ℕ) (r : Finset I) :
    ∃ B, A ⊆ B ∧ Store B (j+r.card*(2*w)) ∧ Shown B (fun b ↦ (r ∩ s b).card) w := by
  induction r using Finset.induction_on with
  | empty =>
    refine ⟨A,Set.Subset.refl _,by simpa,?_⟩
    intro i hi
    simp only [empty_inter,card_empty,Nat.zero_testBit]
    exact hc false
  | @insert i r hi ih =>
    obtain ⟨D,hAD,hD,hr⟩ := ih
    obtain ⟨B,hDB,hB,hout⟩ := increment hD hr (hAD (hu i))
    have he (b) : (insert i r ∩ s b).card =
        (r ∩ s b).card + (decide (i ∈ s b)).toNat := by
      by_cases h : i ∈ s b
      · rw [insert_inter_of_mem h,card_insert_of_notMem (by simp [hi])]
        simp [h]
      · simp [insert_inter_of_notMem h,h]
    rw [card_insert_of_notMem hi,Nat.succ_mul,← Nat.add_assoc]
    refine ⟨B,hAD.trans hDB,hB,?_⟩
    simp only [he]
    exact hout

theorem count_le (w k : ℕ) (hI : Fintype.card I < 2^w) (hk : k < 2^w) :
    Checks (flags I) (fun s ↦ s.card ≤ k) (Fintype.card I*(2*w)+4*w) := by
  apply Checks.fixed
  intro n A s hc hu B j hAB hs
  obtain ⟨D,hBD,hD,hout⟩ := counted hs (hc.more hAB) ((flags I).more hu hAB) w univ
  simp only [univ_inter,card_univ] at hout hD
  have ht := Compare.word_build (fun b ↦ (s b).card) (fun _ ↦ k) (fun _ ↦ true)
    (fun b ↦ ⟨lt_of_le_of_lt (card_le_univ (s b)) hI,hk⟩)
    hout (fun _ _ ↦ (hc.more (hAB.trans hBD)) _) (constant true)
  rw [zero_add] at ht
  have he : Build D (fun b ↦ decide ((s b).card ≤ k)) (4*w) := by
    simpa only [Compare.decideWith_true] using ht
  convert (he D _ (Set.Subset.refl _) hD).keep (Set.insert_subset_insert hBD)
    (Nat.add_assoc ..).le using 2
  funext b
  exact Bool.eq_iff_iff.mpr (by simp)

end SuperlinearMcsp.ParityCost
