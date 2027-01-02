/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.CodeExistence
import SuperlinearMcsp.Switch
import SuperlinearMcsp.Compaction
import SuperlinearMcsp.Walsh
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quantitative ingredients for the recursive linear-size code

This module starts the sparse recursive encoder from Appendix A.2. It first
records the low-weight counting bound and the circuit interface used by its
sparse maps.
-/

open scoped BigOperators Classical
open Finset

namespace SuperlinearMcsp.CodeRecursive

abbrev Bits (n : Nat) := Fin n → ZMod 2

def weight {n : Nat} (x : Bits n) : Nat :=
  ∑ i : Fin n, if x i ≠ 0 then 1 else 0

def support {n : Nat} (x : Bits n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

lemma weight_eq_support_card {n : Nat} (x : Bits n) : weight x = (support x).card := by
  simp [weight, support, Finset.card_filter]

lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · have hval0 : a.val ≠ 0 := by
      intro hz
      exact ha (ZMod.val_injective 2 hz)
    have hval1 : a.val = 1 := by
      have hlt := a.val_lt
      omega
    exact Or.inr (ZMod.val_injective 2 hval1)

lemma support_injective {n : Nat} {x y : Bits n} (h : support x = support y) : x = y := by
  funext i
  have hmem : (i ∈ support x) ↔ (i ∈ support y) := by rw [h]
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases zmod_two_eq_zero_or_one (x i) with hx | hx
  · have hy : y i = 0 := by
      by_contra hny
      have hxy := hmem.mpr hny
      exact hxy hx
    exact hx.trans hy.symm
  · have hy : y i = 1 := by
      rcases zmod_two_eq_zero_or_one (y i) with hy | hy
      · have hxy := hmem.mp (by simp [hx])
        exact False.elim (hxy hy)
      · exact hy
    exact hx.trans hy.symm

lemma binary_low_weight_card_le (n k : Nat) :
    Fintype.card {x : Bits n // weight x ≤ k} ≤
      ∑ i ∈ Finset.range (k + 1), Nat.choose n i := by
  classical
  let emb : {x : Bits n // weight x ≤ k} ↪
      {s : Finset (Fin n) // s.card ≤ k} :=
    ⟨fun x => ⟨support x.val, by rw [← weight_eq_support_card]; exact x.property⟩,
      by
        intro x y h
        apply Subtype.ext
        exact support_injective (congrArg Subtype.val h)⟩
  have hsmall := SuperlinearMcsp.CodeExistence.smallFinsets_card_bound (α := Fin n) k
  exact Fintype.card_le_of_injective emb emb.injective |>.trans (by simpa using hsmall)

lemma binomial_weighted_bound (n k b : Nat) (hk : k ≤ n) :
    b ^ n * (∑ i ∈ Finset.range (k + 1), Nat.choose n i) ≤
      b ^ k * (b + 1) ^ n := by
  classical
  have hfull :
      (∑ i ∈ Finset.range (n + 1), Nat.choose n i * b ^ (n - i)) = (b + 1) ^ n := by
    calc
      _ = (1 + b) ^ n := by
        simpa [one_pow, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using
          (add_pow (1 : Nat) b n).symm
      _ = (b + 1) ^ n := by rw [Nat.add_comm]
  have hsubset : Finset.range (k + 1) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  calc
    b ^ n * (∑ i ∈ Finset.range (k + 1), Nat.choose n i) =
        ∑ i ∈ Finset.range (k + 1), Nat.choose n i * b ^ n := by
          rw [Finset.mul_sum]
          simp_rw [Nat.mul_comm]
    _ ≤ ∑ i ∈ Finset.range (k + 1), Nat.choose n i *
          (b ^ k * b ^ (n - i)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.le_of_lt_succ (by simpa using hi)
      have hiN : i ≤ n := Nat.le_trans hi' hk
      have hexp : n ≤ k + (n - i) := by omega
      have hp : b ^ n ≤ b ^ (k + (n - i)) := by
        by_cases hb : b = 0
        · subst b
          by_cases hn0 : n = 0
          · subst n
            have hk0 : k = 0 := by omega
            subst k
            simp
          · have hexp_pos : 0 < k + (n - i) := by omega
            have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
            simp [Nat.ne_of_gt hn_pos]
        · exact Nat.pow_le_pow_right (by omega) hexp
      rw [pow_add] at hp
      exact Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hp)
    _ ≤ b ^ k * ∑ i ∈ Finset.range (n + 1), Nat.choose n i * b ^ (n - i) := by
      calc
        ∑ i ∈ Finset.range (k + 1), Nat.choose n i * (b ^ k * b ^ (n - i)) =
            ∑ i ∈ Finset.range (k + 1), b ^ k * (Nat.choose n i * b ^ (n - i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ ≤ ∑ i ∈ Finset.range (n + 1), b ^ k * (Nat.choose n i * b ^ (n - i)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro i hi hnot; exact Nat.zero_le _)
        _ = b ^ k * ∑ i ∈ Finset.range (n + 1), Nat.choose n i * b ^ (n - i) := by
            rw [Finset.mul_sum]
    _ = b ^ k * (b + 1) ^ n := by rw [hfull]

lemma low_weight_count_bound {m : Nat} (hm : 4096 < m) :
    Fintype.card {x : Bits m // weight x ≤ m / 4096} ≤ 2 ^ (m / 8) := by
  classical
  let k := m / 4096
  have hk : k ≤ m := by dsimp [k]; omega
  have hsmall := binary_low_weight_card_le m k
  have htail := binomial_weighted_bound m k 256 hk
  have h257 : 257 ^ m ≤ 2 ^ (m / 32 + 31) * 256 ^ m := by
    let q := m / 32
    let r := m % 32
    have hdecomp : 32 * q + r = m := by dsimp [q, r]; omega
    have hr : r < 32 := by dsimp [r]; exact Nat.mod_lt _ (by omega)
    have hblock : 257 ^ 32 ≤ 2 * 256 ^ 32 := by norm_num
    calc
      257 ^ m = 257 ^ (32 * q + r) := by rw [hdecomp]
      _ = (257 ^ 32) ^ q * 257 ^ r := by rw [pow_add, pow_mul]
      _ ≤ (2 * 256 ^ 32) ^ q * (2 ^ r * 256 ^ r) := by
        apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_left hblock q
        · calc
            257 ^ r ≤ (2 * 256) ^ r := Nat.pow_le_pow_left (by norm_num) r
            _ = 2 ^ r * 256 ^ r := by rw [Nat.mul_pow]
      _ = 2 ^ (q + r) * 256 ^ m := by
        have h256 : (256 ^ 32) ^ q * 256 ^ r = 256 ^ (32 * q + r) := by
          rw [← pow_mul, ← pow_add]
        have h2 : 2 ^ q * 2 ^ r = 2 ^ (q + r) := by rw [← pow_add]
        calc
          _ = (2 ^ q * (256 ^ 32) ^ q) * (2 ^ r * 256 ^ r) := by rw [Nat.mul_pow]
          _ = (2 ^ q * 2 ^ r) * ((256 ^ 32) ^ q * 256 ^ r) := by ac_rfl
          _ = 2 ^ (q + r) * 256 ^ (32 * q + r) := by rw [h2, h256]
          _ = 2 ^ (q + r) * 256 ^ m := by rw [hdecomp]
      _ ≤ 2 ^ (m / 32 + 31) * 256 ^ m := by
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_right (by omega)
        dsimp [q, r]
        omega
  have hexp : 8 * k + m / 32 + 31 ≤ m / 8 := by
    dsimp [k]
    omega
  have hsum :
      256 ^ m * (∑ i ∈ Finset.range (k + 1), Nat.choose m i) ≤
        256 ^ k * 257 ^ m := htail
  have hmajor :
      256 ^ m * (∑ i ∈ Finset.range (k + 1), Nat.choose m i) ≤
        256 ^ m * 2 ^ (m / 8) := by
    calc
      _ ≤ 256 ^ k * 257 ^ m := hsum
      _ ≤ 256 ^ k * (2 ^ (m / 32 + 31) * 256 ^ m) := Nat.mul_le_mul_left _ h257
      _ = 256 ^ m * 2 ^ (8 * k + m / 32 + 31) := by
        simp [pow_add, pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ 256 ^ m * 2 ^ (m / 8) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
  have hpos : 0 < 256 ^ m := Nat.pow_pos (by omega)
  have hsumBound : (∑ i ∈ Finset.range (k + 1), Nat.choose m i) ≤ 2 ^ (m / 8) :=
    Nat.le_of_mul_le_mul_left hmajor hpos
  exact hsmall.trans (by simpa [k] using hsumBound)

def sparseMap {m q : Nat} (E : SuperlinearMcsp.Compaction.EightEdgeGraph m q)
    (x : Bits m) : Bits q := fun j =>
  ∑ i : Fin m, ∑ e : Fin 8, if E i e = j then x i else 0

lemma sparseMap_linear {m q : Nat} (E : SuperlinearMcsp.Compaction.EightEdgeGraph m q)
    (x y : Bits m) : sparseMap E (x + y) = sparseMap E x + sparseMap E y := by
  funext j
  simp only [sparseMap, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : E i e = j <;> simp [h]

lemma sparseMap_ne_zero_of_small_support {m q : Nat}
    (E : SuperlinearMcsp.Compaction.EightEdgeGraph m q)
    (hE : ∀ S : Finset (Fin m), 0 < S.card → S.card ≤ m / 4096 →
      5 * S.card < (SuperlinearMcsp.Compaction.neighbors E S).card)
    {x : Bits m} (hx : x ≠ 0) (hsmall : weight x ≤ m / 4096) :
    sparseMap E x ≠ 0 := by
  classical
  let S := support x
  have hScard : S.card ≤ m / 4096 := by simpa [S, weight_eq_support_card] using hsmall
  have hSpos : 0 < S.card := by
    by_contra hn
    have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
    apply hx
    funext i
    have hi : i ∉ S := by simp [hSempty]
    have hnot : x i = 0 := by simpa [S, support] using hi
    exact hnot
  have hexp := hE S hSpos hScard
  have hsingle := SuperlinearMcsp.Compaction.singletonOutputs_gt_twice E S hexp
  have hsinglePos : 0 < (SuperlinearMcsp.Compaction.singletonOutputs E S).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hsinglePos
  have hjmem : j ∈ SuperlinearMcsp.Compaction.singletonOutputs E S := hj
  have hfiber : (SuperlinearMcsp.Compaction.edgeFiber E S j).card = 1 :=
    (Finset.mem_filter.mp hjmem).2
  have hterm : ∀ p : Fin m × Fin 8,
        (if E p.1 p.2 = j then x p.1 else 0) =
          if p ∈ SuperlinearMcsp.Compaction.edgeFiber E S j then (1 : ZMod 2) else 0 := by
      intro p
      by_cases hp : p ∈ SuperlinearMcsp.Compaction.edgeFiber E S j
      · have hpi : p.1 ∈ S := by
          exact (Finset.mem_product.mp ((Finset.mem_filter.mp hp).1)).1
        have hxi : x p.1 = 1 := by
          rcases zmod_two_eq_zero_or_one (x p.1) with hz | ho
          · have : p.1 ∉ S := by simpa [S, support] using hz
            exact (this hpi).elim
          · exact ho
        simp [hp, (Finset.mem_filter.mp hp).2, hxi]
      · by_cases heq : E p.1 p.2 = j
        · have hnotS : p.1 ∉ S := by
            intro hi
            apply hp
            apply Finset.mem_filter.mpr
            constructor
            · exact Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩
            · exact heq
          have hxi : x p.1 = 0 := by
            by_contra hne
            exact hnotS (by simp [S, support, hne])
          simp [heq, hp, hxi]
        · simp [heq, hp]
  have hval : sparseMap E x j = 1 := by
    calc
      sparseMap E x j =
          ∑ p : Fin m × Fin 8, if E p.1 p.2 = j then x p.1 else 0 := by
        simp [sparseMap, Fintype.sum_prod_type]
      _ = ∑ p : Fin m × Fin 8,
          if p ∈ SuperlinearMcsp.Compaction.edgeFiber E S j then (1 : ZMod 2) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hterm p
      _ = (SuperlinearMcsp.Compaction.edgeFiber E S j).card := by
        rw [← Finset.sum_filter]
        simp
      _ = 1 := by simpa using congrArg (fun n : Nat => (n : ZMod 2)) hfiber
  intro hzero
  have hzj := congrFun hzero j
  rw [hval] at hzj
  norm_num at hzj

end SuperlinearMcsp.CodeRecursive
