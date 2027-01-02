/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WitnessOrder

/-!
# Counting canonical witness certificates by their represented subsets
-/

noncomputable section

namespace SuperlinearMcsp.Witness

open Filler
open scoped Classical

variable {q k : ℕ} {s : Finset (Bits q)}

theorem activeValues_card {u : Fin (k + 1) → Slot q}
    (hc : certificate s u) : (activeValues u).card = (activeIndices u).card := by
  classical
  unfold activeValues
  apply Finset.card_image_of_injOn
  intro i hi j hj hij
  have hiact : (u i).1 = true := (Finset.mem_filter.mp hi).2
  have hjact : (u j).1 = true := (Finset.mem_filter.mp hj).2
  by_cases hlt : i.val < j.val
  · have hrank := active_rank_strict hc hlt hjact
    have hrankEq : rank q (u i).2 = rank q (u j).2 := congrArg (rank q) hij
    exact (not_lt_of_ge hrankEq.symm.le hrank).elim
  · by_cases hgt : j.val < i.val
    · have hrank := active_rank_strict hc hgt hiact
      have hrankEq : rank q (u j).2 = rank q (u i).2 := congrArg (rank q) hij.symm
      exact (not_lt_of_ge hrankEq.symm.le hrank).elim
    · exact Fin.ext (by omega)

theorem activeValues_subset {u : Fin (k + 1) → Slot q}
    (hc : certificate s u) : activeValues u ⊆ s := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  have hactive : (u i).1 = true := (Finset.mem_filter.mp hi).2
  have hvalid := hc.2.1 i
  simpa [valid, hactive] using hvalid

theorem activeIndices_bounds {u : Fin (k + 1) → Slot q}
    (hc : certificate s u) :
    1 ≤ (activeIndices u).card ∧ (activeIndices u).card ≤ k + 1 := by
  have hzero : (0 : Fin (k + 1)) ∈ activeIndices u := by
    simp [activeIndices, hc.1]
  constructor
  · have hpos := Finset.card_pos.mpr ⟨0, hzero⟩
    omega
  · calc
      (activeIndices u).card ≤ Finset.univ.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = k + 1 := by simp

theorem canonical_activeIndices_card (S : Finset (Bits q))
    (hbound : S.card ≤ k + 1) :
    (activeIndices (canonical (k := k) S)).card = S.card := by
  by_cases hlt : S.card < k + 1
  · have hEq : activeIndices (canonical (k := k) S) =
        Finset.Iio (⟨S.card, hlt⟩ : Fin (k + 1)) := by
      ext i
      simp only [activeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i.val < S.card
      · simp [canonical, hi, Fin.lt_def]
      · simp [canonical, hi, Fin.lt_def]
    rw [hEq, Fin.card_Iio]
  · have heq : S.card = k + 1 := by omega
    have hEq : activeIndices (canonical (k := k) S) = Finset.univ := by
      ext i
      simp only [activeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i.val < S.card
      · simp [canonical, hi]
      · have hlt' : i.val < k + 1 := i.isLt
        omega
    rw [hEq]
    simp [heq]

theorem canonical_activeValues {S : Finset (Bits q)}
    (hbound : S.card ≤ k + 1) (hj : 1 ≤ S.card)
    (hSsub : S ⊆ s) : activeValues (canonical (k := k) S) = S := by
  have hmem : S ∈ s.powersetCard S.card := Finset.mem_powersetCard.mpr ⟨hSsub, rfl⟩
  have hc := canonical_certificate (k := k) hj hmem
  have hsub : activeValues (canonical (k := k) S) ⊆ S := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hactive : (canonical (k := k) S i).1 = true :=
      (Finset.mem_filter.mp hi).2
    have hlt : i.val < S.card := by
      by_contra hnot
      simp [canonical, hnot] at hactive
    simpa [canonical, hlt] using sortedWitness_mem S ⟨i.val, hlt⟩
  apply Finset.eq_of_subset_of_card_le (s := activeValues (canonical (k := k) S))
    (t := S) hsub
  rw [activeValues_card hc, canonical_activeIndices_card S hbound]

theorem certificate_eq_canonical {u : Fin (k + 1) → Slot q}
    (hc : certificate s u) : u = canonical (k := k) (activeValues u) := by
  let S : Finset (Bits q) := activeValues u
  have hm : S.card = (activeIndices u).card := activeValues_card hc
  have hbounds := activeIndices_bounds hc
  have hboundS : S.card ≤ k + 1 := by rw [hm]; exact hbounds.2
  let pos : Fin S.card → Fin (k + 1) := fun j => ⟨j.val, by omega⟩
  let f : Fin S.card → Fin (2 ^ q) := fun j => rank q (u (pos j)).2
  have hpos_active (j : Fin S.card) : pos j ∈ activeIndices u := by
    apply (active_iff_val_lt_card hc (pos j)).2
    have hlt : j.val < (activeIndices u).card := by rw [← hm]; exact j.isLt
    simpa [pos] using hlt
  have hf_mem (j : Fin S.card) : f j ∈ S.image (rank q) := by
    refine Finset.mem_image.mpr ⟨(u (pos j)).2, ?_, rfl⟩
    exact Finset.mem_image.mpr ⟨pos j, hpos_active j, rfl⟩
  have hf_mono : StrictMono f := by
    intro i j hij
    have hjactive : (u (pos j)).1 = true :=
      (Finset.mem_filter.mp (hpos_active j)).2
    apply active_rank_strict hc _ hjactive
    simpa [pos] using Fin.lt_def.mp hij
  have hf_eq : f = (S.image (rank q)).orderEmbOfFin (rank_image_card S) :=
    Finset.orderEmbOfFin_unique (rank_image_card S) hf_mem hf_mono
  funext i
  change u i = canonical (k := k) S i
  by_cases hi : i.val < S.card
  · let j : Fin S.card := ⟨i.val, hi⟩
    have hpos : pos j = i := Fin.ext rfl
    have hrank : rank q (u i).2 = sortedRank S j := by
      have h := congrFun hf_eq j
      simpa [f, pos, sortedRank, hpos] using h
    have hbits : (u i).2 = sortedWitness S j := by
      apply (rank q).injective
      simpa [sortedWitness] using hrank
    have hbool : (u i).1 = true :=
      (Finset.mem_filter.mp ((active_iff_val_lt_card hc i).2 (by simpa [hm] using hi))).2
    apply Prod.ext
    · simpa [canonical, hi] using hbool
    · simpa [canonical, hi, j] using hbits
  · have hnot : i ∉ activeIndices u := by
      rw [active_iff_val_lt_card hc i]
      simpa [hm] using hi
    have hbool : (u i).1 = false := by
      cases hb : (u i).1 with
      | false => rfl
      | true => exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)).elim
    have hbits : (u i).2 = (fun _ : Fin q => false) := by
      simpa [valid, hbool] using hc.2.1 i
    apply Prod.ext
    · simpa [canonical, hi] using hbool
    · simpa [canonical, hi] using hbits


private abbrev BoundedSubset : Type :=
  {S : Finset (Bits q) // S ⊆ s ∧ 1 ≤ S.card ∧ S.card ≤ k + 1}

private def certificateSubsetEquiv :
    {u : Fin (k + 1) → Slot q // certificate s u} ≃ BoundedSubset (q := q) (k := k) (s := s) := by
  classical
  refine
    { toFun := fun u =>
        ⟨activeValues u.val, activeValues_subset u.property,
          (by rw [activeValues_card u.property]; exact (activeIndices_bounds u.property).1),
          (by rw [activeValues_card u.property]; exact (activeIndices_bounds u.property).2)⟩
      invFun := fun S =>
        ⟨canonical (k := k) S.val,
          canonical_certificate (k := k) S.property.2.1
            (Finset.mem_powersetCard.mpr ⟨S.property.1, rfl⟩)⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro u
    apply Subtype.ext
    exact (certificate_eq_canonical u.property).symm
  · intro S
    apply Subtype.ext
    exact canonical_activeValues S.property.2.2 S.property.2.1 S.property.1

private abbrev SubsetCode : Type :=
  Σ j : {n : ℕ // n ∈ Finset.Ico 1 (k + 2)},
    {S : Finset (Bits q) // S ∈ s.powersetCard j.val}

private def codeToBounded (p : SubsetCode (q := q) (k := k) (s := s)) :
    BoundedSubset (q := q) (k := k) (s := s) := by
  have hS := Finset.mem_powersetCard.mp p.2.property
  have hj := Finset.mem_Ico.mp p.1.property
  refine ⟨p.2.val, hS.1, ?_, ?_⟩ <;> omega

private def boundedToCode (S : BoundedSubset (q := q) (k := k) (s := s)) :
    SubsetCode (q := q) (k := k) (s := s) := by
  have hmem : S.val.card ∈ Finset.Ico 1 (k + 2) := by
    simp only [Finset.mem_Ico]
    omega
  exact ⟨⟨S.val.card, hmem⟩,
    ⟨S.val, Finset.mem_powersetCard.mpr ⟨S.property.1, rfl⟩⟩⟩

private def subsetCodeEquiv :
    SubsetCode (q := q) (k := k) (s := s) ≃ BoundedSubset (q := q) (k := k) (s := s) := by
  classical
  refine
    { toFun := codeToBounded
      invFun := boundedToCode
      left_inv := ?_
      right_inv := ?_ }
  · intro p
    rcases p with ⟨⟨j, hj⟩, ⟨S, hS⟩⟩
    have hcard : S.card = j := (Finset.mem_powersetCard.mp hS).2
    cases hcard
    rfl
  · intro S
    apply Subtype.ext
    rfl

private theorem subsetCode_card :
    Fintype.card (SubsetCode (q := q) (k := k) (s := s)) =
      ∑ j ∈ Finset.Ico 1 (k + 2), (s.powersetCard j).card := by
  classical
  unfold SubsetCode
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  rw [← Finset.sum_coe_sort (s := Finset.Ico 1 (k + 2))
    (f := fun j => (s.powersetCard j).card)]

/-- Certificates are counted by the nonempty witness subsets they encode. -/
theorem certificate_count {q k : ℕ} (s : Finset (Bits q)) :
    (Finset.univ.filter (fun u : Fin (k + 1) → Slot q ↦ certificate s u)).card =
      ∑ j ∈ Finset.Ico 1 (k + 2), (s.powersetCard j).card := by
  classical
  let certs := Finset.univ.filter
    (fun u : Fin (k + 1) → Slot q ↦ certificate s u)
  let certType := {u : Fin (k + 1) → Slot q // certificate s u}
  have hfilter : {u : Fin (k + 1) → Slot q // u ∈ certs} ≃ certType := by
    refine
      { toFun := fun u => ⟨u.val, ?_⟩
        invFun := fun u => ⟨u.val, ?_⟩
        left_inv := by intro u; cases u; rfl
        right_inv := by intro u; cases u; rfl }
    · exact (Finset.mem_filter.mp u.property).2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.property⟩
  calc
    certs.card = Fintype.card {u : Fin (k + 1) → Slot q // u ∈ certs} :=
      (Fintype.card_coe certs).symm
    _ = Fintype.card certType := Fintype.card_congr hfilter
    _ = Fintype.card (BoundedSubset (q := q) (k := k) (s := s)) :=
      Fintype.card_congr certificateSubsetEquiv
    _ = Fintype.card (SubsetCode (q := q) (k := k) (s := s)) :=
      (Fintype.card_congr subsetCodeEquiv).symm
    _ = ∑ j ∈ Finset.Ico 1 (k + 2), (s.powersetCard j).card := subsetCode_card

end SuperlinearMcsp.Witness

end
