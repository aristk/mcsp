/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Expansion
import SuperlinearMcsp.WordRecovery

/-!
# Simultaneous expansion and permutation rigidity

Small supports are already controlled by edge expansion. The remaining
large-support permutations are handled by a separate counting argument.
-/

noncomputable section

namespace SuperlinearMcsp.Rigid

open Finset
open scoped Classical

variable {n : ℕ}

theorem factorial_lower_eight (n : ℕ) :
    ((n : ℝ) / 8) ^ n ≤ (Nat.factorial n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hsmall : n < 2
      · have hnsmall : n = 0 ∨ n = 1 := by omega
        rcases hnsmall with rfl | rfl <;> norm_num
      · have hn2 : 2 ≤ n := by omega
        let m := n / 2
        have hm : m < n := by dsimp [m]; omega
        have hmle : m ≤ n := Nat.le_of_lt hm
        have hfac : Nat.factorial m * (m + 1) ^ (n - m) ≤ Nat.factorial n := by
          simpa [Nat.add_sub_of_le hmle] using
            (Nat.factorial_mul_pow_le_factorial (m := m) (n := n - m))
        have hprod : ((m : ℝ) / 8) ^ m * (m + 1 : ℝ) ^ (n - m) ≤
            (Nat.factorial n : ℝ) := by
          calc
            _ ≤ (Nat.factorial m : ℝ) * (m + 1 : ℝ) ^ (n - m) := by
              gcongr
              exact ih m hm
            _ ≤ (Nat.factorial n : ℝ) := by exact_mod_cast hfac
        by_cases heven : n % 2 = 0
        · have hnEven : n = 2 * m := by dsimp [m]; omega
          have htarget : ((n : ℝ) / 8) ^ n ≤
              ((m : ℝ) / 8) ^ m * (m + 1 : ℝ) ^ (n - m) := by
            rw [hnEven]
            have hsub : 2 * m - m = m := by omega
            simp only [hsub, Nat.cast_mul, Nat.cast_ofNat]
            have hbaseEq : 2 * (m : ℝ) / 8 = (m : ℝ) / 4 := by ring
            rw [hbaseEq]
            have hbase : ((m : ℝ) / 4) ^ 2 ≤ (m : ℝ) / 8 * (m + 1) := by
              nlinarith [sq_nonneg (m : ℝ)]
            calc
              ((m : ℝ) / 4) ^ (2 * m) = (((m : ℝ) / 4) ^ 2) ^ m := by
                rw [← pow_mul]
              _ ≤ ((m : ℝ) / 8 * (m + 1)) ^ m :=
                pow_le_pow_left₀ (by positivity) hbase m
              _ = ((m : ℝ) / 8) ^ m * (m + 1 : ℝ) ^ m := by rw [mul_pow]
          exact htarget.trans hprod
        · have hnOdd : n = 2 * m + 1 := by dsimp [m]; omega
          have hmpos : 1 ≤ m := by rw [hnOdd] at hn2; omega
          have hnR : (n : ℝ) = 2 * (m : ℝ) + 1 := by rw [hnOdd]; push_cast; ring
          have hmposR : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
          have hsmallBase : (n : ℝ) / 24 ≤ (m : ℝ) / 8 := by
            rw [hnR]
            nlinarith [hmposR]
          have hlargeBase : (n : ℝ) / 2 ≤ (m + 1 : ℝ) := by
            rw [hnR]
            nlinarith
          have hconst : (24 : ℝ) ^ m * 2 ^ (m + 1) ≤ 8 ^ (2 * m + 1) := by
            calc
              (24 : ℝ) ^ m * 2 ^ (m + 1) = 2 * 48 ^ m := by
                rw [pow_succ]
                calc
                  (24 : ℝ) ^ m * (2 ^ m * 2) = (24 ^ m * 2 ^ m) * 2 := by ring
                  _ = (24 * 2) ^ m * 2 := by rw [← mul_pow]
                  _ = 2 * 48 ^ m := by norm_num; ring
              _ ≤ 8 * 64 ^ m := by
                have hpow : (48 : ℝ) ^ m ≤ 64 ^ m :=
                  pow_le_pow_left₀ (by norm_num) (by norm_num) m
                calc
                  2 * 48 ^ m ≤ 2 * 64 ^ m := mul_le_mul_of_nonneg_left hpow (by norm_num)
                  _ ≤ 8 * 64 ^ m := by
                    have hnonneg : 0 ≤ (64 : ℝ) ^ m := pow_nonneg (by norm_num) _
                    nlinarith
              _ = 8 ^ (2 * m + 1) := by
                rw [show 2 * m + 1 = (2 * m) + 1 by omega, pow_succ]
                rw [pow_mul]
                norm_num
                ring
          have htarget : ((n : ℝ) / 8) ^ n ≤
              ((n : ℝ) / 24) ^ m * ((n : ℝ) / 2) ^ (m + 1) := by
            rw [hnOdd]
            rw [div_pow, div_pow, div_pow]
            have hnum : ((2 * m + 1 : ℕ) : ℝ) ^ m *
                ((2 * m + 1 : ℕ) : ℝ) ^ (m + 1) =
                  ((2 * m + 1 : ℕ) : ℝ) ^ (2 * m + 1) := by
              rw [← pow_add]
              congr 1
              omega
            rw [← hnum, _root_.div_mul_div_comm]
            exact div_le_div_of_nonneg_left
              (mul_nonneg (pow_nonneg (by positivity) _) (pow_nonneg (by positivity) _))
              (by positivity) hconst
          have hstep : ((n : ℝ) / 24) ^ m * ((n : ℝ) / 2) ^ (m + 1) ≤
              ((m : ℝ) / 8) ^ m * (m + 1 : ℝ) ^ (m + 1) := by
            gcongr
          have hsubOdd : n - m = m + 1 := by omega
          have hprodOdd : ((m : ℝ) / 8) ^ m * (m + 1 : ℝ) ^ (m + 1) ≤
              (Nat.factorial n : ℝ) := by simpa [hsubOdd] using hprod
          exact htarget.trans (hstep.trans hprodOdd)

abbrev Support (p : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ p i ≠ i

theorem dist_id_eq_support (p : Equiv.Perm (Fin n)) :
    Disagreements.dist p (id : Fin n → Fin n) = (Support p).card := by
  classical
  unfold Disagreements.dist Disagreements.bit Support
  simp only [id_eq]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : p i = i <;> simp [h]

theorem outgoing_le_defect (s : Finset (Fin n)) (p : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin n)) (hs : ∀ i ∈ s, p i ≠ i)
    (hf : ∀ i ∉ s, p i = i) :
    (s.filter fun i ↦ τ i ∉ s).card ≤ Disagreements.defect p τ := by
  classical
  let out := s.filter fun i ↦ τ i ∉ s
  have hbit (i : Fin n) (hi : i ∈ out) :
      Disagreements.bit (p (τ i)) (τ (p i)) = 1 := by
    have hmem := Finset.mem_filter.mp hi
    have hpi : p i ≠ i := hs i hmem.1
    have hnot : τ i ∉ s := hmem.2
    have hfixed : p (τ i) = τ i := hf (τ i) hnot
    have hneq : p (τ i) ≠ τ (p i) := by
      rw [hfixed]
      intro h
      apply hpi
      exact (τ.injective h).symm
    exact Disagreements.bit_of_ne hneq
  unfold Disagreements.defect Disagreements.dist
  calc
    out.card = ∑ i ∈ out, 1 := by simp
    _ = ∑ i ∈ out, Disagreements.bit (p (τ i)) (τ (p i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hbit i hi).symm
    _ ≤ ∑ i, Disagreements.bit (p (τ i)) (τ (p i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

theorem rigid_small_support {τ : Fin 48 → Equiv.Perm (Fin n)}
    (h : Flow.Spreads τ) (p : Equiv.Perm (Fin n)) (hs : 2 * (Support p).card ≤ n) :
    Disagreements.dist p (id : Fin n → Fin n) ≤
      24 * ∑ j, Disagreements.defect p (τ j) := by
  have hspread := h (Support p) (by simpa using hs)
  have hout : ∑ j, ((Support p).filter fun i ↦ τ j i ∉ Support p).card ≤
      ∑ j, Disagreements.defect p (τ j) := by
    apply Finset.sum_le_sum
    intro j hj
    apply outgoing_le_defect (Support p) p (τ j)
    · intro i hi
      simpa [Support] using hi
    · intro i hi
      simpa [Support] using hi
  rw [dist_id_eq_support]
  calc
    (Support p).card ≤
        10 * ∑ j, ((Support p).filter fun i ↦ τ j i ∉ Support p).card := hspread
    _ ≤ 10 * ∑ j, Disagreements.defect p (τ j) := Nat.mul_le_mul_left _ hout
    _ ≤ 24 * ∑ j, Disagreements.defect p (τ j) := by omega

theorem exists_disjoint_pairs (p : Equiv.Perm (Fin n)) :
    ∃ I : Finset (Fin n), I ⊆ Support p ∧ Disjoint I (I.image p) ∧
      (Support p).card ≤ 3 * I.card := by
  classical
  let A := Support p
  let C : Finset (Finset (Fin n)) := A.powerset.filter fun I ↦ Disjoint I (I.image p)
  have hC : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [C]
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image C Finset.card hC
  have hIsub : I ⊆ A := (Finset.mem_powerset.mp (Finset.mem_filter.mp hImem).1)
  have hIind : Disjoint I (I.image p) := (Finset.mem_filter.mp hImem).2
  have hcover : A ⊆ I ∪ I.image p ∪ I.image p.symm := by
    intro x hx
    by_contra hnot
    have hxI : x ∉ I := by
      intro h
      apply hnot
      simp [h]
    have hxP : x ∉ I.image p := by
      intro h
      apply hnot
      simp [h]
    have hxPinv : x ∉ I.image p.symm := by
      intro h
      apply hnot
      simp [h]
    have hpx : p x ≠ x := by simpa [A] using hx
    have hpxI : p x ∉ I := by
      intro h
      apply hxPinv
      refine Finset.mem_image.mpr ⟨p x, h, ?_⟩
      simp
    have hnewInd : Disjoint (insert x I) ((insert x I).image p) := by
      rw [Finset.image_insert, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
      constructor
      · simp only [Finset.mem_insert, not_or]
        exact ⟨hpx.symm, hxP⟩
      · exact ⟨hpxI, hIind⟩
    have hnew : insert x I ∈ C := by
      simp only [C, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨by intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyI; exact hx; exact hIsub hyI,
        hnewInd⟩
    have hmax := hImax (insert x I) hnew
    have hcard : (insert x I).card = I.card + 1 := Finset.card_insert_of_notMem hxI
    omega
  have hcard : A.card ≤ 3 * I.card := by
    calc
      A.card ≤ (I ∪ I.image p ∪ I.image p.symm).card := Finset.card_le_card hcover
      _ ≤ I.card + (I.image p).card + (I.image p.symm).card := by
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ = 3 * I.card := by
        rw [Finset.card_image_of_injective _ p.injective,
          Finset.card_image_of_injective _ p.symm.injective]
        omega
  exact ⟨I, hIsub, hIind, hcard⟩

noncomputable def pairEvent (p : Equiv.Perm (Fin n)) (M : Finset (Fin n)) :
    Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun τ ↦ ∀ i ∈ M, τ (p i) = p (τ i)

theorem pairEvent_card_le (p : Equiv.Perm (Fin n)) (M : Finset (Fin n))
    (hdisj : Disjoint M (M.image p)) (r : ℕ) (hM : M.card = r) :
    (pairEvent p M).card ≤ n ^ (n - r) := by
  classical
  let D : Finset (Fin n) := Finset.univ \ M.image p
  let f : {τ : Equiv.Perm (Fin n) // ∀ i ∈ M, τ (p i) = p (τ i)} →
      ({x : Fin n // x ∈ D} → Fin n) := fun τ x ↦ τ.1 x.1
  have hf : Function.Injective f := by
    intro τ σ heq
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ M.image p
    · obtain ⟨i, hiM, rfl⟩ := Finset.mem_image.mp hx
      have hiD : i ∈ D := by
        simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and]
        intro hiImage
        exact (Finset.disjoint_left.mp hdisj hiM hiImage)
      have heqI := congrFun heq ⟨i, hiD⟩
      have hτ := τ.2 i hiM
      have hσ := σ.2 i hiM
      calc
        τ.1 (p i) = p (τ.1 i) := hτ
        _ = p (σ.1 i) := congrArg p heqI
        _ = σ.1 (p i) := hσ.symm
    · have heqX := congrFun heq ⟨x, by simp [D, hx]⟩
      exact heqX
  have hcardSubtype :
      Fintype.card {τ : Equiv.Perm (Fin n) // ∀ i ∈ M, τ (p i) = p (τ i)} =
        (pairEvent p M).card := by
    rw [Fintype.card_subtype]
    simp [pairEvent]
  have hDcard : D.card = n - r := by
    dsimp [D]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ p.injective,
      hM]
    simp
  have htarget : Fintype.card ({x : Fin n // x ∈ D} → Fin n) = n ^ (n - r) := by
    rw [Fintype.card_fun]
    simp [Fintype.card_coe, hDcard]
  rw [← hcardSubtype]
  exact (Fintype.card_le_of_injective f hf).trans_eq htarget

def oneFailureSet (p : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun τ ↦ 24 * Disagreements.defect p τ < (Support p).card

theorem filter_disagreement_card_le (p τ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    (s.filter fun i ↦ p (τ i) ≠ τ (p i)).card ≤ Disagreements.defect p τ := by
  classical
  let bad := s.filter fun i ↦ p (τ i) ≠ τ (p i)
  have hbit (i : Fin n) (hi : i ∈ bad) :
      Disagreements.bit (p (τ i)) (τ (p i)) = 1 := Disagreements.bit_of_ne (Finset.mem_filter.mp hi).2
  unfold Disagreements.defect Disagreements.dist
  calc
    bad.card = ∑ i ∈ bad, 1 := by simp
    _ = ∑ i ∈ bad, Disagreements.bit (p (τ i)) (τ (p i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hbit i hi).symm
    _ ≤ ∑ i, Disagreements.bit (p (τ i)) (τ (p i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

theorem oneFailure_card_bound (p : Equiv.Perm (Fin n))
    (hlarge : n < 2 * (Support p).card) :
    (oneFailureSet p).card ≤ 2 ^ n * n ^ (n - n / 8) := by
  classical
  let a := (Support p).card
  let r := n / 8
  obtain ⟨I, hIsub, hIind, hImass⟩ := exists_disjoint_pairs p
  have hIlarge : n / 8 ≤ I.card := by omega
  have hcover : oneFailureSet p ⊆
      (I.powersetCard r).biUnion fun M ↦ pairEvent p M := by
    intro τ hτ
    have hτ' : 24 * Disagreements.defect p τ < a := by
      simpa [oneFailureSet, a] using (Finset.mem_filter.mp hτ).2
    let bad := I.filter fun i ↦ p (τ i) ≠ τ (p i)
    let good := I.filter fun i ↦ p (τ i) = τ (p i)
    have hbad : bad.card ≤ Disagreements.defect p τ := by
      exact filter_disagreement_card_le p τ I
    have hsplit : good.card + bad.card = I.card := by
      simpa [good, bad] using
        (Finset.card_filter_add_card_filter_not (s := I)
          (p := fun i ↦ p (τ i) = τ (p i)))
    have hgood : r ≤ good.card := by
      omega
    obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq (s := good) hgood
    have hMI : M ∈ I.powersetCard r := by
      rw [Finset.mem_powersetCard]
      exact ⟨hMsub.trans (Finset.filter_subset _ _), hMcard⟩
    have hEvent : τ ∈ pairEvent p M := by
      simp only [pairEvent, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      exact ((Finset.mem_filter.mp (hMsub hi)).2).symm
    exact Finset.mem_biUnion.mpr ⟨M, hMI, hEvent⟩
  have hUnion : (oneFailureSet p).card ≤
      ∑ M ∈ I.powersetCard r, (pairEvent p M).card := by
    calc
      (oneFailureSet p).card ≤ ((I.powersetCard r).biUnion fun M ↦ pairEvent p M).card :=
        Finset.card_le_card hcover
      _ ≤ ∑ M ∈ I.powersetCard r, (pairEvent p M).card := Finset.card_biUnion_le
  have hsum : ∑ M ∈ I.powersetCard r, (pairEvent p M).card ≤
      (I.powersetCard r).card * n ^ (n - r) := by
    calc
      ∑ M ∈ I.powersetCard r, (pairEvent p M).card ≤
          ∑ _M ∈ I.powersetCard r, n ^ (n - r) := by
            apply Finset.sum_le_sum
            intro M hM
            have hMsubI : M ⊆ I := (Finset.mem_powersetCard.mp hM).1
            have hMimageSubI : M.image p ⊆ I.image p := Finset.image_subset_image hMsubI
            have hdisj : Disjoint M (M.image p) :=
              Finset.disjoint_of_subset_left hMsubI
                (Finset.disjoint_of_subset_right hMimageSubI hIind)
            exact pairEvent_card_le p M hdisj r (Finset.mem_powersetCard.mp hM).2
      _ = (I.powersetCard r).card * n ^ (n - r) := by simp
  have hpowset : (I.powersetCard r).card ≤ 2 ^ n := by
    have hsub : I.powersetCard r ⊆ I.powerset := by
      intro M hM
      exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hM).1
    calc
      (I.powersetCard r).card ≤ I.powerset.card := Finset.card_le_card hsub
      _ = 2 ^ I.card := Finset.card_powerset I
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by simpa using I.card_le_univ)
  calc
    (oneFailureSet p).card ≤ (I.powersetCard r).card * n ^ (n - r) := hUnion.trans hsum
    _ ≤ 2 ^ n * n ^ (n - n / 8) := by
      simp only [r]
      exact Nat.mul_le_mul_right _ hpowset

def tupleFailureSet (p : Equiv.Perm (Fin n)) :
    Finset (Fin 48 → Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun τ ↦
    24 * (∑ j, Disagreements.defect p (τ j)) < (Support p).card

theorem tupleFailure_card_le (p : Equiv.Perm (Fin n)) :
    (tupleFailureSet p).card ≤ (oneFailureSet p).card ^ 48 := by
  classical
  let C : Finset (Fin 48 → Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun τ ↦ ∀ j, τ j ∈ oneFailureSet p
  have hsub : tupleFailureSet p ⊆ C := by
    intro τ hτ
    have hτ' : 24 * (∑ j, Disagreements.defect p (τ j)) < (Support p).card :=
      (Finset.mem_filter.mp hτ).2
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    simp only [oneFailureSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hj : Disagreements.defect p (τ j) ≤
        ∑ k : Fin 48, Disagreements.defect p (τ k) :=
      Finset.single_le_sum (f := fun k : Fin 48 ↦ Disagreements.defect p (τ k))
        (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    exact (Nat.mul_le_mul_left 24 hj).trans_lt hτ'
  let P := {τ : Fin 48 → Equiv.Perm (Fin n) // ∀ j, τ j ∈ oneFailureSet p}
  let Q := Fin 48 → {σ : Equiv.Perm (Fin n) // σ ∈ oneFailureSet p}
  let e : P ≃ Q :=
    { toFun := fun τ j ↦ ⟨τ.1 j, τ.2 j⟩
      invFun := fun σ ↦ ⟨fun j ↦ (σ j).1, fun j ↦ (σ j).2⟩
      left_inv := by intro τ; apply Subtype.ext; funext j; rfl
      right_inv := by intro σ; funext j; apply Subtype.ext; rfl }
  have hC : C.card = (oneFailureSet p).card ^ 48 := by
    have hP : C.card = Fintype.card P := by
      symm
      rw [Fintype.card_subtype]
    have hsubtype : Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ oneFailureSet p} =
        (oneFailureSet p).card := by
      rw [Fintype.card_subtype]
      simp
    calc
      C.card = Fintype.card P := hP
      _ = Fintype.card Q := Fintype.card_congr e
      _ = Fintype.card {σ : Equiv.Perm (Fin n) // σ ∈ oneFailureSet p} ^ 48 := by
        simp [Q, Fintype.card_fin]
      _ = (oneFailureSet p).card ^ 48 := by rw [hsubtype]
  exact (Finset.card_le_card hsub).trans_eq hC

def highFailureCover (n : ℕ) : Finset (Fin 48 → Equiv.Perm (Fin n)) :=
  (Finset.univ.filter fun p : Equiv.Perm (Fin n) ↦
    n < 2 * (Support p).card).biUnion fun p ↦ tupleFailureSet p

theorem highFailure_card_bound (n : ℕ) :
    (highFailureCover n).card ≤
      n ^ n * (2 ^ n * n ^ (n - n / 8)) ^ 48 := by
  classical
  let P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun p ↦ n < 2 * (Support p).card
  let C := P.biUnion tupleFailureSet
  have hcard : C.card ≤ ∑ p ∈ P, (tupleFailureSet p).card := Finset.card_biUnion_le
  have hsum : ∑ p ∈ P, (tupleFailureSet p).card ≤ P.card *
      (2 ^ n * n ^ (n - n / 8)) ^ 48 := by
    calc
      ∑ p ∈ P, (tupleFailureSet p).card ≤
          ∑ _p ∈ P, (2 ^ n * n ^ (n - n / 8)) ^ 48 := by
            apply Finset.sum_le_sum
            intro p hp
            exact (tupleFailure_card_le p).trans
              (Nat.pow_le_pow_left
                (oneFailure_card_bound p (Finset.mem_filter.mp hp).2) 48)
      _ = P.card * (2 ^ n * n ^ (n - n / 8)) ^ 48 := by simp
  have hP : P.card ≤ n ^ n := by
    calc
      P.card ≤ Fintype.card (Equiv.Perm (Fin n)) := Finset.card_le_univ _
      _ = Nat.factorial n := by simp [Fintype.card_perm]
      _ ≤ n ^ n := Nat.factorial_le_pow n
  change C.card ≤ n ^ n * (2 ^ n * n ^ (n - n / 8)) ^ 48
  calc
    C.card ≤ P.card * (2 ^ n * n ^ (n - n / 8)) ^ 48 := hcard.trans hsum
    _ ≤ n ^ n * (2 ^ n * n ^ (n - n / 8)) ^ 48 := Nat.mul_le_mul_right _ hP

theorem highFailure_card_lt_half (n : ℕ) (hn : 2 ^ 128 ≤ n) :
    2 * (highFailureCover n).card < Fintype.card (Fin 48 → Equiv.Perm (Fin n)) := by
  classical
  let r := n / 8
  have hnR : (2 : ℝ) ^ 128 ≤ n := by exact_mod_cast hn
  have hnOne : (1 : ℝ) ≤ n := by
    calc
      (1 : ℝ) ≤ (2 : ℝ) ^ 128 := by norm_num
      _ ≤ n := hnR
  have hdiv : 4 * n ≤ 48 * r := by dsimp [r]; omega
  have hexp : n + 48 * (n - r) + 3 * n ≤ 48 * n := by omega
  have hbase : (32 : ℝ) ^ 48 < (n : ℝ) ^ 3 := by
    have hnNat : 32 ^ 25 ≤ n := by
      calc
        32 ^ 25 = (2 ^ 5) ^ 25 := by norm_num
        _ = 2 ^ 125 := (pow_mul (2 : ℕ) 5 25).symm
        _ ≤ 2 ^ 128 := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ n := hn
    have hnat : 32 ^ 48 < n ^ 3 := by
      calc
        32 ^ 48 < 32 ^ 75 := Nat.pow_lt_pow_right (by omega) (by omega)
        _ = (32 ^ 25) ^ 3 := pow_mul (32 : ℕ) 25 3
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hnNat 3
    exact_mod_cast hnat
  have hconstWeak : 2 * (16 : ℝ) ^ (48 * n) ≤ 32 ^ (48 * n) := by
    have hk : 1 ≤ 48 * n := by omega
    have h2 : (2 : ℝ) ≤ 2 ^ (48 * n) := by
      calc
        (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (48 * n) :=
          pow_le_pow_right₀ (a := (2 : ℝ)) (m := 1) (n := 48 * n) (by norm_num) hk
    calc
      2 * 16 ^ (48 * n) ≤ 2 ^ (48 * n) * 16 ^ (48 * n) :=
        mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) _)
      _ = 32 ^ (48 * n) := by
        rw [show (32 : ℝ) = 2 * 16 by norm_num, mul_pow]
  have hconst : 2 * (16 : ℝ) ^ (48 * n) < (n : ℝ) ^ (3 * n) := by
    calc
      2 * 16 ^ (48 * n) ≤ 32 ^ (48 * n) := hconstWeak
      _ = (32 ^ 48) ^ n := by rw [← pow_mul]
      _ < ((n : ℝ) ^ 3) ^ n :=
        pow_lt_pow_left₀ hbase (by positivity) (by omega)
      _ = (n : ℝ) ^ (3 * n) := by rw [← pow_mul]
  have hpow :
      (n : ℝ) ^ (n + 48 * (n - r)) * (2 * (16 : ℝ) ^ (48 * n)) <
        (n : ℝ) ^ (48 * n) := by
    calc
      _ < (n : ℝ) ^ (n + 48 * (n - r)) * (n : ℝ) ^ (3 * n) :=
        mul_lt_mul_of_pos_left hconst (by positivity)
      _ = (n : ℝ) ^ (n + 48 * (n - r) + 3 * n) := by rw [← pow_add]
      _ ≤ (n : ℝ) ^ (48 * n) :=
        pow_le_pow_right₀ hnOne hexp
  have hboundR :
      ((highFailureCover n).card : ℝ) ≤
        (n : ℝ) ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ (n - r)) ^ 48 := by
    exact_mod_cast highFailure_card_bound n
  have hconstAlgebra :
      ((2 : ℝ) ^ n) ^ 48 * (8 : ℝ) ^ (48 * n) = 16 ^ (48 * n) := by
    have hfirst : ((2 : ℝ) ^ n) ^ 48 = (2 : ℝ) ^ (48 * n) := by
      calc
        ((2 : ℝ) ^ n) ^ 48 = (2 : ℝ) ^ (n * 48) := (pow_mul (2 : ℝ) n 48).symm
        _ = (2 : ℝ) ^ (48 * n) := by rw [Nat.mul_comm]
    have hsecond : (8 : ℝ) ^ (48 * n) = (2 : ℝ) ^ (3 * (48 * n)) := by
      calc
        (8 : ℝ) ^ (48 * n) = ((2 : ℝ) ^ 3) ^ (48 * n) := by norm_num
        _ = (2 : ℝ) ^ (3 * (48 * n)) := (pow_mul (2 : ℝ) 3 (48 * n)).symm
    have hthird : (16 : ℝ) ^ (48 * n) = (2 : ℝ) ^ (4 * (48 * n)) := by
      calc
        (16 : ℝ) ^ (48 * n) = ((2 : ℝ) ^ 4) ^ (48 * n) := by norm_num
        _ = (2 : ℝ) ^ (4 * (48 * n)) := (pow_mul (2 : ℝ) 4 (48 * n)).symm
    calc
      ((2 : ℝ) ^ n) ^ 48 * 8 ^ (48 * n) =
          (2 : ℝ) ^ (48 * n) * (2 : ℝ) ^ (3 * (48 * n)) := by
            rw [hfirst, hsecond]
      _ = (2 : ℝ) ^ (48 * n + 3 * (48 * n)) := by rw [← pow_add]
      _ = (2 : ℝ) ^ (4 * (48 * n)) := by
        congr 1
        omega
      _ = 16 ^ (48 * n) := hthird.symm
  have hreal :
      2 * ((highFailureCover n).card : ℝ) < ((Nat.factorial n : ℝ) ^ 48) := by
    have hfac := factorial_lower_eight n
    have hfacPow : ((n : ℝ) / 8) ^ (48 * n) ≤ (Nat.factorial n : ℝ) ^ 48 := by
      have h := pow_le_pow_left₀ (by positivity) hfac 48
      simpa [pow_mul, Nat.mul_comm] using h
    have hmul :
        2 * ((n : ℝ) ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ (n - r)) ^ 48) *
            8 ^ (48 * n) =
          (n : ℝ) ^ (n + 48 * (n - r)) * (2 * 16 ^ (48 * n)) := by
      have hnPow : ((n : ℝ) ^ (n - r)) ^ 48 = (n : ℝ) ^ (48 * (n - r)) := by
        calc
          ((n : ℝ) ^ (n - r)) ^ 48 = (n : ℝ) ^ ((n - r) * 48) :=
            (pow_mul (n : ℝ) (n - r) 48).symm
          _ = (n : ℝ) ^ (48 * (n - r)) := by rw [Nat.mul_comm]
      calc
        _ = 2 * (n : ℝ) ^ n *
              (((2 : ℝ) ^ n) ^ 48 * ((n : ℝ) ^ (n - r)) ^ 48) *
              (8 : ℝ) ^ (48 * n) := by rw [mul_pow]; ring
        _ = 2 * (n : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 48 *
              (n : ℝ) ^ (48 * (n - r)) * (8 : ℝ) ^ (48 * n) := by
              rw [hnPow]
              ring
        _ = 2 * (n : ℝ) ^ n * (n : ℝ) ^ (48 * (n - r)) *
              (((2 : ℝ) ^ n) ^ 48 * (8 : ℝ) ^ (48 * n)) := by ring
        _ = 2 * (n : ℝ) ^ n * (n : ℝ) ^ (48 * (n - r)) *
              (16 : ℝ) ^ (48 * n) := by rw [hconstAlgebra]
        _ = 2 * ((n : ℝ) ^ n * (n : ℝ) ^ (48 * (n - r))) *
              (16 : ℝ) ^ (48 * n) := by ring
        _ = 2 * (n : ℝ) ^ (n + 48 * (n - r)) * 16 ^ (48 * n) := by
              rw [← pow_add]
        _ = (n : ℝ) ^ (n + 48 * (n - r)) * (2 * 16 ^ (48 * n)) := by ring
    have hmulStrict :
        2 * ((n : ℝ) ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ (n - r)) ^ 48) *
            8 ^ (48 * n) <
          (n : ℝ) ^ (48 * n) := by
      rw [hmul]
      exact hpow
    have hnumerical :
        2 * ((n : ℝ) ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ (n - r)) ^ 48) <
          ((n : ℝ) / 8) ^ (48 * n) := by
      rw [div_pow]
      exact (lt_div_iff₀ (by positivity)).2 hmulStrict
    calc
      2 * ((highFailureCover n).card : ℝ) ≤
          2 * ((n : ℝ) ^ n * ((2 : ℝ) ^ n * (n : ℝ) ^ (n - r)) ^ 48) :=
        mul_le_mul_of_nonneg_left hboundR (by norm_num)
      _ < ((n : ℝ) / 8) ^ (48 * n) := hnumerical
      _ ≤ (Nat.factorial n : ℝ) ^ 48 := hfacPow
  have hcardNat :
      2 * (highFailureCover n).card < (Nat.factorial n) ^ 48 := by exact_mod_cast hreal
  simpa [Fintype.card_pi_const, Fintype.card_perm] using hcardNat

theorem exists_spreading_rigid (n : ℕ) (hn : 2 ^ 128 ≤ n) :
    ∃ τ : Fin 48 → Equiv.Perm (Fin n), Flow.Spreads τ ∧ Disagreements.Rigid τ := by
  classical
  let bad : Finset (Fin 48 → Equiv.Perm (Fin n)) :=
    Expansion.badCover n ∪ highFailureCover n
  have hN : 0 < (Fintype.card (Fin 48 → Equiv.Perm (Fin n)) : ℝ) := by positivity
  have hsmall := Expansion.badCover_card_fraction n
  have hlargeNat := highFailure_card_lt_half n hn
  have hlarge : ((highFailureCover n).card : ℝ) <
      (Fintype.card (Fin 48 → Equiv.Perm (Fin n)) : ℝ) / 2 := by
    have hlargeR :
        (2 : ℝ) * (highFailureCover n).card <
          (Fintype.card (Fin 48 → Equiv.Perm (Fin n)) : ℝ) := by exact_mod_cast hlargeNat
    linarith
  have hsum : ((Expansion.badCover n).card : ℝ) + (highFailureCover n).card <
      (Fintype.card (Fin 48 → Equiv.Perm (Fin n)) : ℝ) := by
    linarith
  have hbad : bad.card < Fintype.card (Fin 48 → Equiv.Perm (Fin n)) := by
    have hle : bad.card ≤ (Expansion.badCover n).card + (highFailureCover n).card := by
      exact Finset.card_union_le _ _
    have hleR : (bad.card : ℝ) ≤
        (Expansion.badCover n).card + (highFailureCover n).card := by
      exact_mod_cast hle
    exact_mod_cast (lt_of_le_of_lt hleR hsum)
  obtain ⟨τ, hτ⟩ := Finset.sdiff_nonempty_of_card_lt_card hbad
  have hτbad : τ ∉ bad := (Finset.mem_sdiff.mp hτ).2
  have hτspreadBad : τ ∉ Expansion.badCover n := by
    intro h
    exact hτbad (Finset.mem_union.mpr (Or.inl h))
  have hspread : Flow.Spreads τ := by
    unfold Flow.Spreads
    intro s hs
    have hs' : 2 * s.card ≤ n := by simpa using hs
    by_contra hnot
    have hfail : 10 * ∑ j, (s.filter fun i ↦ τ j i ∉ s).card < s.card := by omega
    exact hτspreadBad (Expansion.fail_mem_badCover τ s hs' hfail)
  have hrigid : Disagreements.Rigid τ := by
    intro p
    by_cases hsmallSupport : 2 * (Support p).card ≤ n
    · exact rigid_small_support hspread p hsmallSupport
    · have hlargeSupport : n < 2 * (Support p).card := by omega
      have hp : p ∈ Finset.univ.filter fun q : Equiv.Perm (Fin n) ↦
          n < 2 * (Support q).card := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlargeSupport⟩
      have hτnotEvent : τ ∉ tupleFailureSet p := by
        intro h
        apply hτbad
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_biUnion.mpr ⟨p, hp, h⟩
      have hdist : (Support p).card ≤
          24 * ∑ j, Disagreements.defect p (τ j) := by
        by_contra h
        have hfail : 24 * ∑ j, Disagreements.defect p (τ j) < (Support p).card :=
          Nat.lt_of_not_ge h
        exact hτnotEvent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfail⟩)
      rw [dist_id_eq_support]
      exact hdist
  exact ⟨τ, hspread, hrigid⟩

end SuperlinearMcsp.Rigid
