/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Expansion
import SuperlinearMcsp.Collected
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sparse marked-record compaction

An eight-edge bipartite graph sends records from a left vertex set to a right
vertex set. The neighborhood API is shared with the sparse linear encoder.
-/

namespace SuperlinearMcsp.Compaction

open Finset
open scoped BigOperators

abbrev EightEdgeGraph (left right : ℕ) := Fin left → Fin 8 → Fin right

def neighbors {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) : Finset (Fin right) :=
  S.biUnion fun i => (Finset.univ : Finset (Fin 8)).image (E i)

theorem eightEdgeGraph_card (left right : ℕ) :
    Fintype.card (EightEdgeGraph left right) = right ^ (8 * left) := by
  classical
  simp [EightEdgeGraph, Fintype.card_fin, ← Nat.pow_mul]

def RestrictedGraph {left right : ℕ} (S : Finset (Fin left))
    (B : Finset (Fin right)) :=
  {E : EightEdgeGraph left right // ∀ i ∈ S, ∀ j, E i j ∈ B}

noncomputable def splitGraph {left right : ℕ} (S : Finset (Fin left)) :
    EightEdgeGraph left right ≃
      (({i : Fin left // i ∈ S} → Fin 8 → Fin right) ×
       ({i : Fin left // i ∉ S} → Fin 8 → Fin right)) where
  toFun E := (fun i j => E i.1 j, fun i j => E i.1 j)
  invFun p i j := if hi : i ∈ S then p.1 ⟨i, hi⟩ j else p.2 ⟨i, hi⟩ j
  left_inv E := by
    funext i j
    by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · funext i j
      simp [i.2]
    · funext i j
      by_cases h : i.1 ∈ S
      · exact (i.2 h).elim
      · simp [h]

noncomputable def restrictedGraphEquiv {left right : ℕ}
    (S : Finset (Fin left)) (B : Finset (Fin right)) :
    RestrictedGraph S B ≃
      (({i : Fin left // i ∈ S} → Fin 8 → B) ×
       ({i : Fin left // i ∉ S} → Fin 8 → Fin right)) where
  toFun E :=
    (fun i j => ⟨E.1 i.1 j, E.2 i.1 i.2 j⟩,
      fun i j => E.1 i.1 j)
  invFun p := ⟨(fun i j => if hi : i ∈ S then (p.1 ⟨i, hi⟩ j).1 else p.2 ⟨i, hi⟩ j), by
      intro i hi j
      simp [hi]⟩
  left_inv E := by
    apply Subtype.ext
    funext i j
    by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · funext i j
      apply Subtype.ext
      simp [i.2]
    · funext i j
      by_cases h : i.1 ∈ S
      · exact (i.2 h).elim
      · simp [h]

noncomputable instance restrictedGraphFintype {left right : ℕ}
    (S : Finset (Fin left)) (B : Finset (Fin right)) : Fintype (RestrictedGraph S B) := by
  classical
  exact Subtype.fintype _

theorem restrictedGraph_card {left right : ℕ} (S : Finset (Fin left))
    (B : Finset (Fin right)) :
    Fintype.card (RestrictedGraph S B) =
      B.card ^ (8 * S.card) * right ^ (8 * (left - S.card)) := by
  classical
  rw [Fintype.card_congr (restrictedGraphEquiv S B), Fintype.card_prod]
  have hcomp : Fintype.card {i : Fin left // i ∉ S} = left - S.card := by
    let T : Finset (Fin left) := Finset.univ \ S
    let e : {i : Fin left // i ∉ S} ≃ T :=
      { toFun := fun i => ⟨i.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, i.2⟩⟩
        invFun := fun i => ⟨i.1, (Finset.mem_sdiff.mp i.2).2⟩
        left_inv := by intro i; cases i; rfl
        right_inv := by intro i; cases i; rfl }
    calc
      Fintype.card {i : Fin left // i ∉ S} = Fintype.card T := Fintype.card_congr e
      _ = T.card := Fintype.card_coe T
      _ = left - S.card := by
        dsimp [T]
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
        simp
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [hcomp]
  rw [← Nat.pow_mul, ← Nat.pow_mul]

def confinedGraphSet {left right : ℕ} (S : Finset (Fin left))
    (B : Finset (Fin right)) : Finset (EightEdgeGraph left right) :=
  Finset.univ.filter fun E => ∀ i ∈ S, ∀ j, E i j ∈ B

theorem confinedGraphSet_card {left right : ℕ} (S : Finset (Fin left))
    (B : Finset (Fin right)) :
    (confinedGraphSet S B).card = B.card ^ (8 * S.card) * right ^ (8 * (left - S.card)) := by
  classical
  unfold confinedGraphSet
  rw [← Fintype.card_subtype]
  exact restrictedGraph_card S B

def badFor {left right : ℕ} (S : Finset (Fin left)) :
    Finset (EightEdgeGraph left right) :=
  Finset.univ.filter fun E => (neighbors E S).card ≤ 5 * S.card

theorem badFor_card_le {left right : ℕ} (S : Finset (Fin left))
    (hroom : 5 * S.card ≤ right) :
    (badFor (left := left) (right := right) S).card ≤ Nat.choose right (5 * S.card) *
      (5 * S.card) ^ (8 * S.card) * right ^ (8 * (left - S.card)) := by
  classical
  let Bsets := (Finset.univ : Finset (Fin right)).powersetCard (5 * S.card)
  have hsub : badFor (left := left) (right := right) S ⊆
      Bsets.biUnion (fun B => confinedGraphSet S B) := by
    intro E hE
    have hbound : (neighbors E S).card ≤ 5 * S.card := (Finset.mem_filter.mp hE).2
    obtain ⟨B, hNB, hBc⟩ := Finset.exists_superset_card_eq hbound (by simpa using hroom)
    have hB : B ∈ Bsets := by
      simp [Bsets, hBc]
    have hconf : E ∈ confinedGraphSet S B := by
      change E ∈ Finset.univ.filter (fun F => ∀ i ∈ S, ∀ j, F i j ∈ B)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i hi j
      apply hNB
      unfold neighbors
      exact Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    exact Finset.mem_biUnion.mpr ⟨B, hB, hconf⟩
  calc
    (badFor (left := left) (right := right) S).card ≤
      (Bsets.biUnion fun B => confinedGraphSet S B).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ B ∈ Bsets, (confinedGraphSet S B).card := Finset.card_biUnion_le
    _ = Nat.choose right (5 * S.card) *
          (5 * S.card) ^ (8 * S.card) * right ^ (8 * (left - S.card)) := by
      calc
        _ = ∑ B ∈ Bsets,
              (5 * S.card) ^ (8 * S.card) * right ^ (8 * (left - S.card)) := by
          apply Finset.sum_congr rfl
          intro B hB
          rw [confinedGraphSet_card]
          rw [(Finset.mem_powersetCard.mp hB).2]
        _ = Nat.choose right (5 * S.card) *
              ((5 * S.card) ^ (8 * S.card) * right ^ (8 * (left - S.card))) := by
          simp [Bsets, Finset.card_powersetCard, Finset.sum_const]
        _ = _ := by simp [Nat.mul_assoc]

def badAtSize {left right : ℕ} (s : ℕ) : Finset (EightEdgeGraph left right) :=
  Finset.univ.filter fun E => ∃ S : Finset (Fin left),
    S.card = s ∧ (neighbors E S).card ≤ 5 * s

theorem badAtSize_card_le {left right s : ℕ} (hroom : 5 * s ≤ right) :
    (badAtSize (left := left) (right := right) s).card ≤
      Nat.choose left s * Nat.choose right (5 * s) *
        (5 * s) ^ (8 * s) * right ^ (8 * (left - s)) := by
  classical
  let Ssets := (Finset.univ : Finset (Fin left)).powersetCard s
  have hsub : badAtSize (left := left) (right := right) s ⊆
      Ssets.biUnion (fun S => badFor (left := left) (right := right) S) := by
    intro E hE
    obtain ⟨S, hScard, hSbad⟩ := (Finset.mem_filter.mp hE).2
    have hS : S ∈ Ssets := by simp [Ssets, hScard]
    have hEbad : E ∈ badFor S := by
      simp [badFor, hScard, hSbad]
    exact Finset.mem_biUnion.mpr ⟨S, hS, hEbad⟩
  calc
    (badAtSize (left := left) (right := right) s).card ≤
      (Ssets.biUnion fun S => badFor (left := left) (right := right) S).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ S ∈ Ssets, (badFor (left := left) (right := right) S).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ S ∈ Ssets,
          Nat.choose right (5 * s) * (5 * s) ^ (8 * s) *
            right ^ (8 * (left - s)) := by
      apply Finset.sum_le_sum
      intro S hS
      have hScard : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hroomS : 5 * S.card ≤ right := by omega
      have hbound := badFor_card_le (left := left) (right := right) S hroomS
      rw [← hScard]
      exact hbound
    _ = Nat.choose left s * Nat.choose right (5 * s) *
          (5 * s) ^ (8 * s) * right ^ (8 * (left - s)) := by
      simp [Ssets, Finset.card_powersetCard, Finset.sum_const, Nat.mul_assoc]

def badGraphs {left right max : ℕ} : Finset (EightEdgeGraph left right) :=
  Finset.univ.filter fun E => ∃ S : Finset (Fin left),
    0 < S.card ∧ S.card ≤ max ∧ (neighbors E S).card ≤ 5 * S.card

theorem badGraphs_subset_layers {left right max : ℕ} :
    badGraphs (left := left) (right := right) (max := max) ⊆
      ((Finset.range (max + 1)).filter (fun s => 0 < s)).biUnion
        (fun s => badAtSize (left := left) (right := right) s) := by
  classical
  intro E hE
  obtain ⟨S, hSpos, hSmax, hSbad⟩ := (Finset.mem_filter.mp hE).2
  have hs : S.card ∈ (Finset.range (max + 1)).filter (fun s => 0 < s) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hEsize : E ∈ badAtSize S.card := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨S, rfl, hSbad⟩⟩
  exact Finset.mem_biUnion.mpr ⟨S.card, hs, hEsize⟩

theorem layer_ratio_bound {left right s : ℕ} (hs : 0 < s) (hsleft : s ≤ left)
    (hroom : 5 * s ≤ right)
    (hbase : (4 ^ 7 * 125 : ℝ) * left * s ^ 2 ≤ right ^ 3) :
    (left.choose s : ℝ) * (right.choose (5 * s) : ℝ) *
        (5 * s : ℝ) ^ (8 * s) * (right : ℝ) ^ (8 * (left - s)) ≤
      (right : ℝ) ^ (8 * left) * (1 / 4 : ℝ) ^ s := by
  have hrightN : 0 < right := by omega
  have hright : (0 : ℝ) < (right : ℝ) := by exact_mod_cast hrightN
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hL : (left.choose s : ℝ) ≤ (4 * (left : ℝ) / s) ^ s := by
    exact SuperlinearMcsp.Expansion.choose_le_four_mul left s hs hsleft
  have hR : (right.choose (5 * s) : ℝ) ≤
      (4 * (right : ℝ) / (5 * s)) ^ (5 * s) := by
    have h := SuperlinearMcsp.Expansion.choose_le_four_mul right (5 * s)
      (by omega) hroom
    simpa using h
  have hbaseR : (4 ^ 6 * 125 : ℝ) * left * s ^ 2 / right ^ 3 ≤ 1 / 4 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < right ^ 3)).2
    nlinarith [hbase]
  have hprob : (left.choose s : ℝ) * (right.choose (5 * s) : ℝ) *
        (5 * s / right : ℝ) ^ (8 * s) ≤ (1 / 4 : ℝ) ^ s := by
    calc
      _ ≤ (4 * (left : ℝ) / s) ^ s *
          (4 * (right : ℝ) / (5 * s)) ^ (5 * s) * (5 * s / right) ^ (8 * s) := by
        gcongr
      _ = ((4 ^ 6 * 125 : ℝ) * left * s ^ 2 / right ^ 3) ^ s := by
        rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
        field_simp
        ring
      _ ≤ (1 / 4 : ℝ) ^ s := by
        exact pow_le_pow_left₀ (by positivity) hbaseR s
  have hcancel : (5 * s : ℝ) ^ (8 * s) * (right : ℝ) ^ (8 * (left - s)) =
      (right : ℝ) ^ (8 * left) * (5 * s / right : ℝ) ^ (8 * s) := by
    rw [div_pow]
    have hexp : 8 * (left - s) + 8 * s = 8 * left := by omega
    rw [← hexp, pow_add]
    field_simp
  calc
    (left.choose s : ℝ) * (right.choose (5 * s) : ℝ) *
        (5 * s : ℝ) ^ (8 * s) * (right : ℝ) ^ (8 * (left - s)) =
      ((left.choose s : ℝ) * (right.choose (5 * s) : ℝ)) *
        ((5 * s : ℝ) ^ (8 * s) * (right : ℝ) ^ (8 * (left - s))) := by ring
    _ = ((left.choose s : ℝ) * (right.choose (5 * s) : ℝ)) *
        ((right : ℝ) ^ (8 * left) * (5 * s / right) ^ (8 * s)) := by rw [hcancel]
    _ = (right : ℝ) ^ (8 * left) *
        ((left.choose s : ℝ) * (right.choose (5 * s) : ℝ) *
          (5 * s / right) ^ (8 * s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprob (by positivity)

theorem exists_eightEdgeExpander (left right max : ℕ)
    (hright : 0 < right) (hroom : 5 * max ≤ right) (hsmall : 2 * max ≤ left)
    (hbase : ∀ s, 0 < s → s ≤ max →
      (4 ^ 7 * 125 : ℝ) * left * s ^ 2 ≤ right ^ 3) :
    ∃ E : EightEdgeGraph left right,
      ∀ S : Finset (Fin left), 0 < S.card → S.card ≤ max →
        5 * S.card < (neighbors E S).card := by
  classical
  let bad := badGraphs (left := left) (right := right) (max := max)
  let sizes := (Finset.range (max + 1)).filter (fun s => 0 < s)
  have hbadNat : bad.card ≤ ∑ s ∈ sizes, (badAtSize (left := left) (right := right) s).card := by
    calc
      bad.card ≤ (sizes.biUnion fun s => badAtSize (left := left) (right := right) s).card :=
        Finset.card_le_card (by simpa [bad, sizes] using
          (badGraphs_subset_layers (left := left) (right := right) (max := max)))
      _ ≤ ∑ s ∈ sizes, (badAtSize (left := left) (right := right) s).card :=
        Finset.card_biUnion_le
  have hsizes : sizes ⊆ SuperlinearMcsp.Expansion.candidateSizes left := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    have hsr : s ∈ Finset.range (max + 1) := hs'.1
    have hsp : 0 < s := hs'.2
    have hsm : s ≤ max := by simpa using Finset.mem_range.mp hsr
    have hsl : s ≤ left := by omega
    simp [SuperlinearMcsp.Expansion.candidateSizes, hsp]
    omega
  have hweightSum : (∑ s ∈ sizes, (1 / 4 : ℝ) ^ s) < 1 / 3 := by
    have hle : (∑ s ∈ sizes, (1 / 4 : ℝ) ^ s) ≤
        ∑ s ∈ SuperlinearMcsp.Expansion.candidateSizes left, (1 / 4 : ℝ) ^ s := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsizes
      intro s hs hsn
      positivity
    exact lt_of_le_of_lt hle
      (SuperlinearMcsp.Expansion.candidate_weight_sum_lt_third left)
  have hbadReal : (bad.card : ℝ) < (right : ℝ) ^ (8 * left) := by
    have hbadCast : (bad.card : ℝ) ≤
        ∑ s ∈ sizes, ((badAtSize (left := left) (right := right) s).card : ℝ) := by
      exact_mod_cast hbadNat
    have hsum : (∑ s ∈ sizes,
        ((badAtSize (left := left) (right := right) s).card : ℝ)) ≤
        ∑ s ∈ sizes, (right : ℝ) ^ (8 * left) * (1 / 4 : ℝ) ^ s := by
      apply Finset.sum_le_sum
      intro s hs
      have hs' := Finset.mem_filter.mp hs
      have hspos : 0 < s := hs'.2
      have hsle : s ≤ max := by
        have hsr := Finset.mem_range.mp hs'.1
        omega
      have hroomS : 5 * s ≤ right := by omega
      have hbaseS := hbase s hspos hsle
      have hnat := badAtSize_card_le (left := left) (right := right) (s := s) hroomS
      have hnatR : ((badAtSize (left := left) (right := right) s).card : ℝ) ≤
          (left.choose s : ℝ) * (right.choose (5 * s) : ℝ) *
            (5 * s : ℝ) ^ (8 * s) * (right : ℝ) ^ (8 * (left - s)) := by
        exact_mod_cast hnat
      exact hnatR.trans (layer_ratio_bound hspos (by omega) hroomS hbaseS)
    have htotal : 0 < (right : ℝ) ^ (8 * left) := by positivity
    calc
      (bad.card : ℝ) ≤
          (right : ℝ) ^ (8 * left) * ∑ s ∈ sizes, (1 / 4 : ℝ) ^ s := by
        calc
          (bad.card : ℝ) ≤ ∑ s ∈ sizes,
              ((badAtSize (left := left) (right := right) s).card : ℝ) := hbadCast
          _ ≤ ∑ s ∈ sizes, (right : ℝ) ^ (8 * left) * (1 / 4 : ℝ) ^ s := hsum
          _ = _ := by rw [Finset.mul_sum]
      _ < (right : ℝ) ^ (8 * left) * (1 / 3 : ℝ) :=
        mul_lt_mul_of_pos_left hweightSum htotal
      _ < (right : ℝ) ^ (8 * left) := by nlinarith [htotal]
  have hbadNatLt : bad.card < (Finset.univ : Finset (EightEdgeGraph left right)).card := by
    rw [Finset.card_univ, eightEdgeGraph_card]
    exact_mod_cast hbadReal
  obtain ⟨E, hEu, hEnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbadNatLt
  refine ⟨E, ?_⟩
  intro S hSpos hSmax
  by_contra hnot
  have hSbad : (neighbors E S).card ≤ 5 * S.card := by omega
  have hEbad : E ∈ bad := by
    simp only [bad, badGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨S, hSpos, hSmax, hSbad⟩
  exact hEnot hEbad

theorem encoder_graph_exists (m q b : ℕ) (hq : 2 * q = m)
    (hb : 4096 * b ≤ m) (hm : 0 < m) :
    ∃ E : EightEdgeGraph m q,
      ∀ S : Finset (Fin m), 0 < S.card → S.card ≤ b →
        5 * S.card < (neighbors E S).card := by
  have hqpos : 0 < q := by omega
  have hroom : 5 * b ≤ q := by omega
  have hsmall : 2 * b ≤ m := by omega
  have hbase : ∀ s, 0 < s → s ≤ b →
      (4 ^ 7 * 125 : ℝ) * m * s ^ 2 ≤ q ^ 3 := by
    intro s hs hsb
    have hsBound : 2048 * s ≤ q := by omega
    have hsBoundR : (2048 : ℝ) * s ≤ q := by exact_mod_cast hsBound
    have hsq : (2048 : ℝ) ^ 2 * s ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith [hsBoundR]
    have hprod : (2048 : ℝ) ^ 2 * q * s ^ 2 ≤ (q : ℝ) ^ 3 := by
      calc
        (2048 : ℝ) ^ 2 * q * s ^ 2 = q * ((2048 : ℝ) ^ 2 * s ^ 2) := by ring
        _ ≤ q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (q : ℝ) ^ 3 := by ring
    have hqeq : (m : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq.symm
    rw [hqeq]
    nlinarith [hprod]
  exact exists_eightEdgeExpander m q b hqpos hroom hsmall hbase

theorem records_graph_exists (k q b : ℕ) (hq : 64 * q = k)
    (hb : 2 ^ 20 * b ≤ k) (hk : 0 < k) :
    ∃ E : EightEdgeGraph (2 * k) q,
      ∀ S : Finset (Fin (2 * k)), 0 < S.card → S.card ≤ b →
        5 * S.card < (neighbors E S).card := by
  have hqpos : 0 < q := by omega
  have hroom : 5 * b ≤ q := by omega
  have hsmall : 2 * b ≤ 2 * k := by omega
  have hbase : ∀ s, 0 < s → s ≤ b →
      (4 ^ 7 * 125 : ℝ) * ((2 * k : ℕ) : ℝ) * s ^ 2 ≤ (q : ℝ) ^ 3 := by
    intro s hs hsb
    have hsBound : 16384 * s ≤ q := by omega
    have hsBoundR : (16384 : ℝ) * s ≤ q := by exact_mod_cast hsBound
    have hsq : (16384 : ℝ) ^ 2 * s ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith [hsBoundR]
    have hprod : (16384 : ℝ) ^ 2 * q * s ^ 2 ≤ (q : ℝ) ^ 3 := by
      calc
        (16384 : ℝ) ^ 2 * q * s ^ 2 = q * ((16384 : ℝ) ^ 2 * s ^ 2) := by ring
        _ ≤ q * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (q : ℝ) ^ 3 := by ring
    have hqeq : ((2 * k : ℕ) : ℝ) = 128 * (q : ℝ) := by
      exact_mod_cast (by omega : 2 * k = 128 * q)
    rw [hqeq]
    nlinarith [hprod]
  exact exists_eightEdgeExpander (2 * k) q b hqpos hroom hsmall hbase

def outputNeighbors {left right : ℕ} (E : EightEdgeGraph left right)
    (i : Fin left) : Finset (Fin right) := (Finset.univ : Finset (Fin 8)).image (E i)

theorem graph_matching_exists {left right b : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (hS : S.card ≤ b)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card) :
    ∃ f : {i : Fin left // i ∈ S} → Fin right,
      Function.Injective f ∧ ∀ i, f i ∈ outputNeighbors E i.1 := by
  classical
  let t : {i : Fin left // i ∈ S} → Finset (Fin right) := fun i => outputNeighbors E i.1
  have hhall : ∀ U : Finset {i : Fin left // i ∈ S}, U.card ≤ (U.biUnion t).card := by
    intro U
    let T : Finset (Fin left) := U.image Subtype.val
    have hcard : T.card = U.card := by
      dsimp [T]
      exact Finset.card_image_of_injective _ Subtype.val_injective
    have hsub : T ⊆ S := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact j.property
    by_cases hU : U.card = 0
    · simp [hU]
    · have hTpos : 0 < T.card := by omega
      have hTle : T.card ≤ b := (Finset.card_le_card hsub).trans hS
      have hex := hexp T hTpos hTle
      have hneigh : neighbors E T = U.biUnion t := by
        ext r
        simp [neighbors, T, t, outputNeighbors]
      rw [← hneigh]
      omega
  exact (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall

noncomputable def graphMatching {left right b : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (hS : S.card ≤ b)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card) :
    {i : Fin left // i ∈ S} → Fin right :=
  Classical.choose (graph_matching_exists E S hS hexp)

theorem graphMatching_injective {left right b : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (hS : S.card ≤ b)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card) :
    Function.Injective (graphMatching E S hS hexp) :=
  (Classical.choose_spec (graph_matching_exists E S hS hexp)).1

theorem graphMatching_mem {left right b : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (hS : S.card ≤ b)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card) (i : {i : Fin left // i ∈ S}) :
    graphMatching E S hS hexp i ∈ outputNeighbors E i.1 :=
  (Classical.choose_spec (graph_matching_exists E S hS hexp)).2 i

noncomputable def placeByInjective {α : Type*} {right : ℕ}
    (f : α → Fin right) (j : Fin right) : Option α := by
  classical
  exact if h : ∃ i, f i = j then some (Classical.choose h) else none

theorem placeByInjective_eq_some_iff {α : Type*} {right : ℕ}
    {f : α → Fin right} (hf : Function.Injective f) (j : Fin right) (i : α) :
    placeByInjective f j = some i ↔ f i = j := by
  classical
  unfold placeByInjective
  by_cases h : ∃ a, f a = j
  · have hchoose : f (Classical.choose h) = j := Classical.choose_spec h
    constructor
    · intro hp
      have hp' : some (Classical.choose h) = some i := by simpa [h] using hp
      have hEq : Classical.choose h = i := Option.some.inj hp'
      simpa [hEq] using hchoose
    · intro hfi
      have hEq : Classical.choose h = i := hf (hchoose.trans hfi.symm)
      simp [h, hEq]
  · constructor
    · simp [h]
    · intro hfi
      exact False.elim (h ⟨i, hfi⟩)

theorem placeByInjective_subtype_map_eq_some_iff {left right : ℕ}
    {S : Finset (Fin left)}
    {f : {x : Fin left // x ∈ S} → Fin right} (hf : Function.Injective f)
    (j : Fin right) (i : Fin left) :
    (placeByInjective f j).map Subtype.val = some i ↔
      ∃ x : {x : Fin left // x ∈ S}, f x = j ∧ x.1 = i := by
  classical
  constructor
  · intro h
    cases hp : placeByInjective f j with
    | none => simp [hp] at h
    | some x =>
      have hx := (placeByInjective_eq_some_iff hf j x).mp hp
      have hval : x.1 = i := Option.some.inj (by simpa [hp] using h)
      exact ⟨x, hx, hval⟩
  · rintro ⟨x, hx, hval⟩
    have hp := (placeByInjective_eq_some_iff hf j x).2 hx
    simp [hp, hval]

noncomputable def graphCollector {left right b : ℕ} (E : EightEdgeGraph left right)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card) :
    SuperlinearMcsp.LookupRows.Collector left right :=
  fun S j => if hS : S.card ≤ b then
    (placeByInjective (graphMatching E S hS hexp) j).map Subtype.val
  else none

theorem graphCollector_apply {left right b : ℕ} (E : EightEdgeGraph left right)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card)
    (S : Finset (Fin left)) (j : Fin right) (hS : S.card ≤ b) :
    graphCollector E hexp S j =
      (placeByInjective (graphMatching E S hS hexp) j).map Subtype.val := by
  unfold graphCollector
  simp [hS]

theorem graphCollector_collects {left right b : ℕ} (E : EightEdgeGraph left right)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card) :
    SuperlinearMcsp.LookupRows.Collects b (graphCollector E hexp) := by
  constructor
  · intro S hS i
    constructor
    · rintro ⟨j, hj⟩
      rw [graphCollector_apply E hexp S j hS] at hj
      obtain ⟨x, _, hxi⟩ :=
        (placeByInjective_subtype_map_eq_some_iff
          (graphMatching_injective E S hS hexp) j i).mp hj
      exact hxi ▸ x.property
    · intro hi
      let x : {x : Fin left // x ∈ S} := ⟨i, hi⟩
      refine ⟨graphMatching E S hS hexp x, ?_⟩
      rw [graphCollector_apply E hexp S _ hS]
      exact (placeByInjective_subtype_map_eq_some_iff
        (graphMatching_injective E S hS hexp) _ i).mpr ⟨x, rfl, rfl⟩
  · intro S hS j k i hj hk
    rw [graphCollector_apply E hexp S j hS] at hj
    rw [graphCollector_apply E hexp S k hS] at hk
    obtain ⟨x, hxj, hxi⟩ :=
      (placeByInjective_subtype_map_eq_some_iff
        (graphMatching_injective E S hS hexp) j i).mp hj
    obtain ⟨y, hyk, hyi⟩ :=
      (placeByInjective_subtype_map_eq_some_iff
        (graphMatching_injective E S hS hexp) k i).mp hk
    have hxy : x = y := Subtype.ext (hxi.trans hyi.symm)
    subst y
    exact hxj.symm.trans hyk

theorem graphCollector_uses_edge {left right b : ℕ} (E : EightEdgeGraph left right)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card)
    (S : Finset (Fin left)) (hS : S.card ≤ b) (j : Fin right) (i : Fin left)
    (hp : graphCollector E hexp S j = some i) :
    ∃ e : Fin 8, E i e = j := by
  rw [graphCollector_apply E hexp S j hS] at hp
  obtain ⟨x, hfj, hxi⟩ :=
    (placeByInjective_subtype_map_eq_some_iff
      (graphMatching_injective E S hS hexp) j i).mp hp
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp
    (graphMatching_mem E S hS hexp x)
  refine ⟨e, ?_⟩
  calc
    E i e = E x.1 e := (congrArg (fun z : Fin left => E z e) hxi).symm
    _ = graphMatching E S hS hexp x := heq
    _ = j := hfj

theorem encoder_graph_collector_exists (m q b : ℕ) (hq : 2 * q = m)
    (hb : 4096 * b ≤ m) (hm : 0 < m) :
    ∃ E : EightEdgeGraph m q, ∃ p : SuperlinearMcsp.LookupRows.Collector m q,
      (∀ S : Finset (Fin m), 0 < S.card → S.card ≤ b →
        5 * S.card < (neighbors E S).card) ∧
      SuperlinearMcsp.LookupRows.Collects b p := by
  obtain ⟨E, hexp⟩ := encoder_graph_exists m q b hq hb hm
  exact ⟨E, graphCollector E hexp, hexp, graphCollector_collects E hexp⟩

theorem records_graph_collector_exists (k q b : ℕ) (hq : 64 * q = k)
    (hb : 2 ^ 20 * b ≤ k) (hk : 0 < k) :
    ∃ E : EightEdgeGraph (2 * k) q,
      ∃ p : SuperlinearMcsp.LookupRows.Collector (2 * k) q,
        (∀ S : Finset (Fin (2 * k)), 0 < S.card → S.card ≤ b →
          5 * S.card < (neighbors E S).card) ∧
        SuperlinearMcsp.LookupRows.Collects b p := by
  obtain ⟨E, hexp⟩ := records_graph_exists k q b hq hb hk
  exact ⟨E, graphCollector E hexp, hexp, graphCollector_collects E hexp⟩

def activeEdges {left : ℕ} (S : Finset (Fin left)) : Finset (Fin left × Fin 8) :=
  S ×ˢ (Finset.univ : Finset (Fin 8))

def edgeFiber {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (r : Fin right) : Finset (Fin left × Fin 8) :=
  (activeEdges S).filter fun e => E e.1 e.2 = r

def singletonOutputs {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) : Finset (Fin right) :=
  (neighbors E S).filter fun r => (edgeFiber E S r).card = 1

theorem activeEdges_eq_fiber_union {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) :
    activeEdges S = (neighbors E S).biUnion (edgeFiber E S) := by
  classical
  ext e
  constructor
  · intro he
    have he' : e.1 ∈ S ∧ e.2 ∈ (Finset.univ : Finset (Fin 8)) :=
      Finset.mem_product.mp he
    refine Finset.mem_biUnion.mpr ⟨E e.1 e.2, ?_, ?_⟩
    · unfold neighbors
      exact Finset.mem_biUnion.mpr
        ⟨e.1, he'.1, Finset.mem_image.mpr ⟨e.2, he'.2, rfl⟩⟩
    · simp [edgeFiber, activeEdges, he'.1]
  · intro he
    rcases Finset.mem_biUnion.mp he with ⟨r, hr, he⟩
    exact (Finset.mem_filter.mp he).1

theorem edgeFiber_disjoint {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) :
    (neighbors E S : Set (Fin right)).PairwiseDisjoint (edgeFiber E S) := by
  intro r hr t ht hrt
  change Disjoint (edgeFiber E S r) (edgeFiber E S t)
  rw [Finset.disjoint_left]
  intro e he1 he2
  have h1 := (Finset.mem_filter.mp he1).2
  have h2 := (Finset.mem_filter.mp he2).2
  exact hrt (h1.symm.trans h2)

theorem edgeFiber_card_sum {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) :
    (activeEdges S).card = ∑ r ∈ neighbors E S, (edgeFiber E S r).card := by
  rw [activeEdges_eq_fiber_union, Finset.card_biUnion (edgeFiber_disjoint E S)]

theorem edgeFiber_pos_of_neighbor {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) {r : Fin right} (hr : r ∈ neighbors E S) :
    0 < (edgeFiber E S r).card := by
  classical
  unfold neighbors at hr
  obtain ⟨i, hi, himg⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨e, he, her⟩ := Finset.mem_image.mp himg
  apply Finset.card_pos.mpr
  refine ⟨(i, e), ?_⟩
  simp [edgeFiber, activeEdges, hi, her]

theorem singletonOutputs_gt_twice {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (hexp : 5 * S.card < (neighbors E S).card) :
    2 * S.card < (singletonOutputs E S).card := by
  classical
  let N := neighbors E S
  let U := singletonOutputs E S
  have htotal : (∑ r ∈ N, (edgeFiber E S r).card) = 8 * S.card := by
    calc
      _ = (activeEdges S).card := (edgeFiber_card_sum E S).symm
      _ = S.card * 8 := by simp [activeEdges]
      _ = 8 * S.card := by omega
  have hcount : (∑ r ∈ N, if (edgeFiber E S r).card = 1 then 1 else 0) = U.card := by
    rw [← Finset.sum_filter]
    simp [U, singletonOutputs, N]
  have hterm : ∀ r ∈ N,
      2 ≤ (edgeFiber E S r).card +
        (if (edgeFiber E S r).card = 1 then 1 else 0) := by
    intro r hr
    by_cases h : (edgeFiber E S r).card = 1
    · simp [h]
    · have hp := edgeFiber_pos_of_neighbor E S hr
      have htwo : 2 ≤ (edgeFiber E S r).card := by omega
      simp [h, htwo]
  have hsumlower : 2 * N.card ≤ 8 * S.card + U.card := by
    have h := Finset.sum_le_sum hterm
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    rw [Finset.sum_add_distrib, htotal, hcount] at h
    simpa [N, Nat.mul_comm] using h
  have hsumlower' : 2 * (neighbors E S).card ≤
      8 * S.card + (singletonOutputs E S).card := by
    simpa [N, U] using hsumlower
  omega

noncomputable def singletonWitnessEdge {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (r : {r : Fin right // r ∈ singletonOutputs E S}) :
    Fin left × Fin 8 := by
  have hr := Finset.mem_filter.mp r.property
  exact Classical.choose (Finset.card_pos.mp (edgeFiber_pos_of_neighbor E S hr.1))

theorem singletonWitnessEdge_mem {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (r : {r : Fin right // r ∈ singletonOutputs E S}) :
    singletonWitnessEdge E S r ∈ edgeFiber E S r.1 :=
  Classical.choose_spec (Finset.card_pos.mp
    (edgeFiber_pos_of_neighbor E S (Finset.mem_filter.mp r.property).1))

def singletonLefts {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) : Finset (Fin left) :=
  S.filter fun i => ∃ e : Fin 8, (edgeFiber E S (E i e)).card = 1

theorem singletonLefts_subset {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) : singletonLefts E S ⊆ S := by
  exact Finset.filter_subset _ _

theorem singletonOutputs_card_le_eight_mul {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) :
    (singletonOutputs E S).card ≤ 8 * (singletonLefts E S).card := by
  classical
  let U := singletonOutputs E S
  let R := singletonLefts E S
  let f : {r : Fin right // r ∈ U} → ({i : Fin left // i ∈ R} × Fin 8) := fun r =>
    (⟨(singletonWitnessEdge E S r).1, by
      have hedge := singletonWitnessEdge_mem E S r
      have hleft := (Finset.mem_product.mp (Finset.mem_filter.mp hedge).1).1
      have hdegr := (Finset.mem_filter.mp r.property).2
      have heq := (Finset.mem_filter.mp hedge).2
      exact Finset.mem_filter.mpr ⟨hleft, (singletonWitnessEdge E S r).2, by rw [heq]; exact hdegr⟩⟩,
      (singletonWitnessEdge E S r).2)
  have hf : Function.Injective f := by
    intro r r' h
    have hfst := congrArg (fun z => z.1.1) h
    have hsnd := congrArg Prod.snd h
    apply Subtype.ext
    have hedge := singletonWitnessEdge_mem E S r
    have hedge' := singletonWitnessEdge_mem E S r'
    have hval := congrArg (fun z : Fin left × Fin 8 => E z.1 z.2)
      (Prod.ext hfst hsnd)
    have hr := (Finset.mem_filter.mp hedge).2
    have hr' := (Finset.mem_filter.mp hedge').2
    exact hr.symm.trans (hval.trans hr')
  have hcard := Fintype.card_le_of_injective f hf
  simpa [U, R, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin,
    Nat.mul_comm] using hcard

theorem singleton_report_quarter {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (hexp : 5 * S.card < (neighbors E S).card) :
    S.card < 4 * (singletonLefts E S).card := by
  have hsingle := singletonOutputs_gt_twice E S hexp
  have hcards := singletonOutputs_card_le_eight_mul E S
  omega

def peelNext {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) : Finset (Fin left) := S \ singletonLefts E S

theorem peelNext_subset {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) : peelNext E S ⊆ S := Finset.sdiff_subset

theorem peelNext_card_le {left right b : ℕ} (E : EightEdgeGraph left right)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card)
    (S : Finset (Fin left)) (hS : S.card ≤ b) :
    4 * (peelNext E S).card ≤ 3 * S.card := by
  have hcard : (peelNext E S).card = S.card - (singletonLefts E S).card := by
    rw [peelNext, Finset.card_sdiff_of_subset (singletonLefts_subset E S)]
  by_cases hzero : S.card = 0
  · have hrzero : (singletonLefts E S).card = 0 := by
      have hsub := singletonLefts_subset E S
      have hle : (singletonLefts E S).card ≤ S.card := Finset.card_le_card hsub
      omega
    rw [hcard, hzero, hrzero]
  · have hreport := singleton_report_quarter E S (hexp S (Nat.pos_of_ne_zero hzero) hS)
    rw [hcard]
    omega

theorem peelNext_card_lt {left right b : ℕ} (E : EightEdgeGraph left right)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card)
    (S : Finset (Fin left)) (hS : S.card ≤ b) (hpos : 0 < S.card) :
    4 * (peelNext E S).card < 3 * S.card := by
  have hreport := singleton_report_quarter E S (hexp S hpos hS)
  have hcard : (peelNext E S).card = S.card - (singletonLefts E S).card := by
    rw [peelNext, Finset.card_sdiff_of_subset (singletonLefts_subset E S)]
  rw [hcard]
  omega

def peelState {left right : ℕ} (E : EightEdgeGraph left right) :
    Finset (Fin left) → ℕ → Finset (Fin left)
  | S, 0 => S
  | S, r + 1 => peelState E (peelNext E S) r

theorem peelState_subset {left right : ℕ} (E : EightEdgeGraph left right)
    (S : Finset (Fin left)) (r : ℕ) : peelState E S r ⊆ S := by
  induction r generalizing S with
  | zero => exact Finset.Subset.rfl
  | succ r ih =>
      exact (ih (peelNext E S)).trans (peelNext_subset E S)

theorem peelState_geometric {left right b : ℕ} (E : EightEdgeGraph left right)
    (hexp : ∀ T : Finset (Fin left), 0 < T.card → T.card ≤ b →
      5 * T.card < (neighbors E T).card)
    (S : Finset (Fin left)) (hS : S.card ≤ b) (r : ℕ) :
    4 ^ r * (peelState E S r).card ≤ 3 ^ r * S.card := by
  induction r generalizing S with
  | zero => simp [peelState]
  | succ r ih =>
      have hstep := peelNext_card_le E hexp S hS
      have hsub := peelNext_subset E S
      have hnext : (peelNext E S).card ≤ b :=
        (Finset.card_le_card hsub).trans hS
      have hind := ih (peelNext E S) hnext
      calc
        4 ^ (r + 1) * (peelState E S (r + 1)).card =
            4 * (4 ^ r * (peelState E (peelNext E S) r).card) := by
              simp [peelState, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
        _ ≤ 4 * (3 ^ r * (peelNext E S).card) := Nat.mul_le_mul_left _ hind
        _ = 3 ^ r * (4 * (peelNext E S).card) := by ring
        _ ≤ 3 ^ r * (3 * S.card) := Nat.mul_le_mul_left _ hstep
        _ = 3 ^ (r + 1) * S.card := by ring

end SuperlinearMcsp.Compaction
