/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import SuperlinearMcsp.SignedPacking

/-!
# Explicit finite alphabets for signed packing

The proof uses only cardinality inequalities.  In particular, it does not
evaluate the very large central binomial coefficient.
-/

open scoped BigOperators

namespace SuperlinearMcsp.SignedPacking

noncomputable section

def blockV : ℕ := alphabetBits blockUniverseWidth blockSetWidth

theorem blockV_lower : 24 ≤ blockV := by
  have hr : 1 ≤ blockSetWidth := by norm_num [blockSetWidth]
  have hmid : blockSetWidth ≤ blockUniverseWidth / 2 := by
    norm_num [blockSetWidth, blockUniverseWidth]
  have hmono : Nat.choose blockUniverseWidth 1 ≤
      Nat.choose blockUniverseWidth blockSetWidth := by
    have aux : ∀ k, 1 ≤ k → k ≤ blockUniverseWidth / 2 →
        Nat.choose blockUniverseWidth 1 ≤ Nat.choose blockUniverseWidth k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => intro hle; simp
      | succ k hk ih =>
          intro hle
          exact (ih (by omega)).trans
            (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact aux blockSetWidth hr hmid
  have hchoose : 2 ^ 24 ≤ Nat.choose blockUniverseWidth blockSetWidth := by
    simpa [blockUniverseWidth, blockSetWidth] using hmono
  change 24 ≤ Nat.log 2 (Nat.choose blockUniverseWidth blockSetWidth)
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) hchoose

set_option exponentiation.threshold 100000 in
theorem blockV_upper : blockV ≤ 131072 := by
  have hchoose : Nat.choose blockUniverseWidth blockSetWidth ≤ 2 ^ 98304 := by
    calc
      Nat.choose blockUniverseWidth blockSetWidth ≤ blockUniverseWidth ^ blockSetWidth :=
        Nat.choose_le_pow _ _
      _ = 2 ^ 98304 := by
        calc
          blockUniverseWidth ^ blockSetWidth =
              blockSetWidth ^ (2 * blockSetWidth) := by
            rw [blockUniverseWidth, Nat.pow_mul]
          _ = (2 ^ 12) ^ (2 * 2 ^ 12) := by rw [blockSetWidth]
          _ = 2 ^ (12 * (2 * 2 ^ 12)) := by rw [← Nat.pow_mul]
          _ = 2 ^ 98304 := by congr 1
  have hceil : Nat.clog 2 (Nat.choose blockUniverseWidth blockSetWidth) ≤ 98304 :=
    Nat.clog_le_of_le_pow (b := 2) (x := Nat.choose blockUniverseWidth blockSetWidth)
      (y := 98304) hchoose
  exact (Nat.log_le_clog 2 _).trans (by omega)

abbrev LayerAt (n j : ℕ) :=
  {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard j}

abbrev BlockLayer (j : ℕ) := LayerAt blockUniverseWidth j

theorem layerAt_card (n j : ℕ) : Fintype.card (LayerAt n j) = Nat.choose n j := by
  calc
    Fintype.card (LayerAt n j) = ((Finset.univ : Finset (Fin n)).powersetCard j).card :=
      Fintype.card_coe _
    _ = Nat.choose n j := by simp

theorem blockLayer_card (j : ℕ) : Fintype.card (BlockLayer j) =
    Nat.choose blockUniverseWidth j := layerAt_card blockUniverseWidth j

def layerEncoder (n r v : ℕ) (hv : v = alphabetBits n r) (hr : r ≤ n) :
    Fin (2 ^ v) ↪ LayerAt n r := by
  have hcard : 2 ^ v ≤ Fintype.card (LayerAt n r) := by
    rw [layerAt_card, hv, alphabetBits]
    exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.choose_pos hr))
  exact (Fin.castLEEmb hcard).trans (Fintype.equivFin _).symm.toEmbedding

def blockSetEncoder : Fin (2 ^ blockV) ↪ BlockLayer blockSetWidth :=
  layerEncoder blockUniverseWidth blockSetWidth blockV rfl
    (by norm_num [blockUniverseWidth, blockSetWidth])

theorem blockLayer_pred_card_le :
    Fintype.card (BlockLayer (blockSetWidth - 1)) ≤ 2 ^ (blockV - 10) := by
  have hv := blockV_lower
  have hratio := choose_pred_ratio_log (n := blockUniverseWidth) (k := blockSetWidth)
    (by norm_num [blockSetWidth]) (by norm_num [blockUniverseWidth, blockSetWidth])
  have hbound := block_neighbor_ratios_small.1
  have hsmall : (Nat.choose blockUniverseWidth (blockSetWidth - 1) : ℚ) /
      (2 : ℚ) ^ blockV < (1 : ℚ) / (2 : ℚ) ^ 10 := lt_of_lt_of_le hratio hbound
  have hprod : (Nat.choose blockUniverseWidth (blockSetWidth - 1) : ℚ) *
      (2 : ℚ) ^ 10 < (2 : ℚ) ^ blockV := by
    have h := (div_lt_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ blockV)
      (by positivity : (0 : ℚ) < (2 : ℚ) ^ 10)).mp hsmall
    simpa using h
  have hdecomp : (2 : ℚ) ^ blockV =
      (2 : ℚ) ^ (blockV - 10) * (2 : ℚ) ^ 10 := by
    calc
      (2 : ℚ) ^ blockV = (2 : ℚ) ^ (blockV - 10 + 10) := by
        rw [Nat.sub_add_cancel (by omega : 10 ≤ blockV)]
      _ = (2 : ℚ) ^ (blockV - 10) * (2 : ℚ) ^ 10 := by rw [pow_add]
  have hsmall' : (Nat.choose blockUniverseWidth (blockSetWidth - 1) : ℚ) <
      (2 : ℚ) ^ (blockV - 10) := by
    rw [hdecomp] at hprod
    exact lt_of_mul_lt_mul_right hprod (by positivity)
  have hnat : Nat.choose blockUniverseWidth (blockSetWidth - 1) < 2 ^ (blockV - 10) := by
    exact_mod_cast hsmall'
  rw [blockLayer_card]
  exact hnat.le

theorem blockLayer_succ_card_le :
    Fintype.card (BlockLayer (blockSetWidth + 1)) ≤
      2 ^ (24 + blockV - 10) := by
  have hv := blockV_lower
  have hratio := choose_succ_ratio_log (n := blockUniverseWidth) (k := blockSetWidth)
    (by norm_num [blockSetWidth]) (by norm_num [blockUniverseWidth, blockSetWidth])
  have hbound := block_neighbor_ratios_small.2
  have hsmall : (Nat.choose blockUniverseWidth (blockSetWidth + 1) : ℚ) /
      (((blockUniverseWidth : ℕ) : ℚ) * (2 : ℚ) ^ blockV) <
        (1 : ℚ) / (2 : ℚ) ^ 10 := by
    -- The ratio theorem's denominator is the product `N * 2^v`.
    have h := lt_of_lt_of_le hratio hbound
    simpa only [blockV] using h
  have hN : (blockUniverseWidth : ℚ) = (2 : ℚ) ^ 24 := by
    norm_num [blockUniverseWidth, blockSetWidth]
  have hprod : (Nat.choose blockUniverseWidth (blockSetWidth + 1) : ℚ) *
      (2 : ℚ) ^ 10 < (2 : ℚ) ^ (24 + blockV) := by
    have h := (div_lt_div_iff₀ (by positivity :
      (0 : ℚ) < (blockUniverseWidth : ℚ) * (2 : ℚ) ^ blockV)
      (by positivity : (0 : ℚ) < (2 : ℚ) ^ 10)).mp hsmall
    rw [hN, ← pow_add] at h
    simpa [mul_assoc, mul_comm, mul_left_comm] using h
  have hdecomp : (2 : ℚ) ^ (24 + blockV) =
      (2 : ℚ) ^ (24 + blockV - 10) * (2 : ℚ) ^ 10 := by
    calc
      (2 : ℚ) ^ (24 + blockV) = (2 : ℚ) ^ (24 + blockV - 10 + 10) := by
        rw [Nat.sub_add_cancel (by omega : 10 ≤ 24 + blockV)]
      _ = (2 : ℚ) ^ (24 + blockV - 10) * (2 : ℚ) ^ 10 := by rw [pow_add]
  have hsmall' : (Nat.choose blockUniverseWidth (blockSetWidth + 1) : ℚ) <
      (2 : ℚ) ^ (24 + blockV - 10) := by
    rw [hdecomp] at hprod
    exact lt_of_mul_lt_mul_right hprod (by positivity)
  have hnat : Nat.choose blockUniverseWidth (blockSetWidth + 1) <
      2 ^ (24 + blockV - 10) := by exact_mod_cast hsmall'
  rw [blockLayer_card]
  exact hnat.le

/-- Any finite alphabet fitting in `2^k` slots has a zero-padded injective code. -/
def finiteAlphabetCode {α : Type*} [Fintype α] (k : ℕ)
    (h : Fintype.card α ≤ 2 ^ k) : α ↪ Fin (2 ^ k) :=
  (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb h)

theorem exists_block_layer_codes :
    Nonempty (BlockLayer (blockSetWidth - 1) ↪ Fin (2 ^ (blockV - 10))) ∧
    Nonempty (BlockLayer (blockSetWidth + 1) ↪ Fin (2 ^ (24 + blockV - 10))) := by
  exact ⟨⟨finiteAlphabetCode _ blockLayer_pred_card_le⟩,
    ⟨finiteAlphabetCode _ blockLayer_succ_card_le⟩⟩

theorem phi_message_bit_bound (t v p q : ℕ) (hv : 24 ≤ v)
    (hparts : p + q = t) (hphi : 4 * t ≤ 5 * p) :
    t + (v - 10) * p + (v + 24) * q ≤ t * v - t := by
  have hsub : v - 10 + 10 = v := by omega
  have hleft : (v - 10) * p + 10 * p = v * p := by
    calc
      (v - 10) * p + 10 * p = ((v - 10) + 10) * p := by rw [Nat.add_mul]
      _ = v * p := by rw [hsub]
  have hright : (v + 24) * q = v * q + 24 * q := by rw [Nat.add_mul]
  have hprod : v * p + v * q = v * t := by rw [← Nat.mul_add, hparts]
  have hp : 17 * p ≥ 13 * t := by omega
  have htv : t * v = v * t := Nat.mul_comm _ _
  omega

theorem psi_message_bit_bound (t v p q : ℕ) (hv : 24 ≤ v)
    (hparts : p + q = t) (hpsi : ¬ 4 * t ≤ 5 * p) :
    t + (24 + v) * p + (24 + v - 10) * q ≤ (24 + v) * t - t := by
  have hsub : 24 + v - 10 + 10 = 24 + v := by omega
  have hleft : (24 + v - 10) * q + 10 * q = (24 + v) * q := by
    calc
      (24 + v - 10) * q + 10 * q = ((24 + v - 10) + 10) * q := by rw [Nat.add_mul]
      _ = (24 + v) * q := by rw [hsub]
  have hprod : (24 + v) * p + (24 + v) * q = (24 + v) * t := by
    rw [← Nat.mul_add, hparts]
  have hp : 10 * q ≥ 2 * t := by omega
  omega

theorem blockUniverseWidth_eq : blockUniverseWidth = 2 ^ 24 := by
  norm_num [blockUniverseWidth, blockSetWidth]

theorem blockV_exact : blockV = Nat.log 2 (Nat.choose (2 ^ 24) (2 ^ 12)) := by
  change Nat.log 2 (Nat.choose blockUniverseWidth blockSetWidth) = _
  rw [blockUniverseWidth_eq, blockSetWidth]

abbrev RawBlockMessage := Fin blockUniverseWidth × Fin (2 ^ blockV)

theorem rawBlockMessage_card_le : Fintype.card RawBlockMessage ≤
    2 ^ (24 + blockV) := by
  rw [show Fintype.card RawBlockMessage = blockUniverseWidth * 2 ^ blockV by
    simp [RawBlockMessage], blockUniverseWidth_eq, ← pow_add]

abbrev BlockPattern (t p : ℕ) :=
  {J : Finset (Fin t) // J ∈ (Finset.univ : Finset (Fin t)).powersetCard p}

theorem blockPattern_card (t p : ℕ) : Fintype.card (BlockPattern t p) =
    Nat.choose t p := by
  calc
    Fintype.card (BlockPattern t p) =
        ((Finset.univ : Finset (Fin t)).powersetCard p).card := Fintype.card_coe _
    _ = Nat.choose t p := by simp

end

end SuperlinearMcsp.SignedPacking
