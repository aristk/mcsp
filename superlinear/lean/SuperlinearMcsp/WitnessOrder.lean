/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Witness
import Mathlib.Data.Finset.Sort

/-!
# Canonical witness certificates and their active subsets
-/

noncomputable section

namespace SuperlinearMcsp.Witness

open Filler
open scoped Classical

variable {q k : ℕ} {s : Finset (Bits q)}

def activeIndices (u : Fin (k + 1) → Slot q) : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun i => (u i).1 = true

def activeValues (u : Fin (k + 1) → Slot q) : Finset (Bits q) :=
  (activeIndices u).image fun i => (u i).2

theorem active_down {u : Fin (k + 1) → Slot q} (hc : certificate s u)
    {i j : Fin (k + 1)} (hij : i.val ≤ j.val) (hj : (u j).1 = true) :
    (u i).1 = true := by
  have hstep : ∀ n (hn : n < k + 1), (u ⟨n, hn⟩).1 = true →
      ∀ i, i.val ≤ n → (u i).1 = true := by
    intro n
    induction n with
    | zero =>
      intro hn ha i hi
      have hzero : i.val = 0 := by omega
      have heq : i = ⟨0, hn⟩ := Fin.ext hzero
      simpa [heq] using ha
    | succ n ih =>
      intro hn ha i hi
      by_cases heq : i.val = n + 1
      · have hidx : i = ⟨n + 1, hn⟩ := Fin.ext heq
        simpa [hidx] using ha
      · have hi' : i.val ≤ n := by omega
        let p : Fin k := ⟨n, by omega⟩
        have hidx : p.succ = (⟨n + 1, hn⟩ : Fin (k + 1)) := Fin.ext rfl
        have hdest : (u p.succ).1 = true := by simpa [hidx] using ha
        have hlink := hc.2.2 p
        have hprev : (u p.castSucc).1 = true := (hlink hdest).1
        have hprev' : (u ⟨n, by omega⟩).1 = true := by
          have heq' : p.castSucc = (⟨n, by omega⟩ : Fin (k + 1)) := Fin.ext rfl
          simpa [heq'] using hprev
        exact ih (by omega) hprev' i hi'
  exact hstep j.val j.isLt hj i hij

theorem active_iff_val_lt_card {u : Fin (k + 1) → Slot q}
    (hc : certificate s u) (i : Fin (k + 1)) :
    i ∈ activeIndices u ↔ i.val < (activeIndices u).card := by
  constructor
  · intro hi
    have hactive : (u i).1 = true := (Finset.mem_filter.mp hi).2
    have hsubset : Finset.Iic i ⊆ activeIndices u := by
      intro j hj
      have hjle : j.val ≤ i.val := Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp hj)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, active_down hc hjle hactive⟩
    have hcard := Finset.card_le_card hsubset
    have hiic : (Finset.Iic i).card = i.val + 1 := by simp
    omega
  · intro hi
    by_contra hnot
    have hsubset : activeIndices u ⊆ Finset.Iio i := by
      intro j hj
      have hactive : (u j).1 = true := (Finset.mem_filter.mp hj).2
      have hnotle : ¬ i.val ≤ j.val := by
        intro hle
        have := active_down hc hle hactive
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
      exact Finset.mem_Iio.mpr (by omega)
    have hcard := Finset.card_le_card hsubset
    have hiio : (Finset.Iio i).card = i.val := by simp
    omega

theorem active_rank_strict {u : Fin (k + 1) → Slot q}
    (hc : certificate s u) {i j : Fin (k + 1)} (hij : i.val < j.val)
    (hj : (u j).1 = true) : rank q (u i).2 < rank q (u j).2 := by
  have hstep : ∀ n (hn : n < k + 1), (u ⟨n, hn⟩).1 = true →
      ∀ i, i.val < n → rank q (u i).2 < rank q (u ⟨n, hn⟩).2 := by
    intro n
    induction n with
    | zero =>
      intro hn _ i hi
      omega
    | succ n ih =>
      intro hn ha i hi
      let p : Fin k := ⟨n, by omega⟩
      have hidx : p.succ = (⟨n + 1, hn⟩ : Fin (k + 1)) := Fin.ext rfl
      have hdest : (u p.succ).1 = true := by simpa [hidx] using ha
      have hlink := hc.2.2 p
      have hparts := hlink hdest
      have hprevIdx : p.castSucc = (⟨n, by omega⟩ : Fin (k + 1)) := Fin.ext rfl
      have hprev : (u ⟨n, by omega⟩).1 = true := by
        simpa [hprevIdx] using hparts.1
      have hstepRank : rank q (u p.castSucc).2 < rank q (u p.succ).2 := hparts.2
      by_cases hieq : i.val = n
      · have heq : i = p.castSucc := Fin.ext (by simp [p, hieq])
        simpa [heq, hidx] using hstepRank
      · have hi' : i.val < n := by omega
        have hrec := ih (by omega) hprev i hi'
        exact hrec.trans (by simpa [hprevIdx, hidx] using hstepRank)
  exact hstep j.val j.isLt hj i hij

theorem rank_image_card (S : Finset (Bits q)) :
    (S.image (rank q)).card = S.card :=
  Finset.card_image_of_injective _ (rank q).injective

def sortedRank (S : Finset (Bits q)) (i : Fin S.card) : Fin (2 ^ q) :=
  (S.image (rank q)).orderEmbOfFin (rank_image_card S) i

def sortedWitness (S : Finset (Bits q)) (i : Fin S.card) : Bits q :=
  (rank q).symm (sortedRank S i)

theorem sortedWitness_mem (S : Finset (Bits q)) (i : Fin S.card) :
    sortedWitness S i ∈ S := by
  have hi := (S.image (rank q)).orderEmbOfFin_mem (rank_image_card S) i
  obtain ⟨w, hw, hrank⟩ := Finset.mem_image.mp hi
  have hbits : sortedWitness S i = w := by
    apply (rank q).injective
    simp [sortedWitness, sortedRank, hrank]
  simpa [hbits] using hw

theorem sortedRank_strict (S : Finset (Bits q)) {i j : Fin S.card} (hij : i < j) :
    sortedRank S i < sortedRank S j :=
  (S.image (rank q)).orderEmbOfFin (rank_image_card S) |>.strictMono hij

def canonical (S : Finset (Bits q)) (i : Fin (k + 1)) : Slot q :=
  if hi : i.val < S.card then (true, sortedWitness S ⟨i.val, hi⟩) else (false, fun _ => false)

theorem canonical_certificate {S : Finset (Bits q)} {j : ℕ}
    (hj : 1 ≤ j) (hS : S ∈ s.powersetCard j) :
    certificate s (canonical (k := k) S) := by
  have hScard : S.card = j := (Finset.mem_powersetCard.mp hS).2
  have hSsub : S ⊆ s := (Finset.mem_powersetCard.mp hS).1
  constructor
  · have h0Nat : 0 < S.card := by omega
    have h0 : (0 : Fin (k + 1)).val < S.card := by simpa using h0Nat
    dsimp only [canonical]
    rw [dite_eq_left h0]
  constructor
  · intro i
    by_cases hi : i.val < S.card
    · simp [valid, canonical, hi, hSsub (sortedWitness_mem S ⟨i.val, hi⟩)]
    · simp [valid, canonical, hi]
  · intro i
    dsimp only [link]
    intro hd
    by_cases hi : i.succ.val < S.card
    · have hprev : i.castSucc.val < S.card := by
        have hlt : i.castSucc.val < i.succ.val := by simp
        omega
      have hlt : (⟨i.castSucc.val, hprev⟩ : Fin S.card) < ⟨i.succ.val, hi⟩ := by
        apply Fin.mk_lt_mk.mpr
        exact Fin.lt_def.mp Fin.castSucc_lt_succ
      have hrank := sortedRank_strict S hlt
      have hprevNat : i.val < S.card := by simpa using hprev
      have hnextNat : i.val + 1 < S.card := by simpa using hi
      constructor
      · simp [canonical, hprevNat]
      · simpa [canonical, sortedWitness, hprevNat, hnextNat] using hrank
    · have hi' : ¬ i.succ.val < S.card := hi
      simp only [Fin.val_succ] at hi'
      simp [canonical, hi'] at hd



end SuperlinearMcsp.Witness

end
