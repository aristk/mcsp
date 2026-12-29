/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WeightTail
import DenseMcsp.MixtureSign

set_option linter.unusedSectionVars false

/-!
# Existence of a good wiring for the intersecting code (§4.1)

Given an additive map `Zmap` from the inputs into words of length `L`, all nonzero images of
sufficient weight, a random wiring of `N` output bits (each a mixture of `T` terms) has the weight
and the intersection property for all inputs, by the union bound.
-/

namespace DenseMcsp

open Finset

variable {L T N : ℕ} {X : Type} [Fintype X] [DecidableEq X] [AddCommGroup X]

/-- The output word of the wiring `W` on the input `x`. -/
def outBit (Zmap : X → Fin L → ZMod 2) (W : Fin N → Fin T → Bool × Fin L) (x : X) (k : Fin N) :
    ZMod 2 := mixVal T (Zmap x) (W k)

theorem exists_wiring {w : ℕ} (hL : 0 < L) (Zmap : X → Fin L → ZMod 2)
    (hZ : ∀ x, x ≠ 0 → (64 : ℝ) / 33 ≤
      ((univ.filter fun c => Zmap x c ≠ 0).card : ℝ) / L * T)
    (hsmall : (Fintype.card X : ℝ) * (2 ^ w * (13 / 16 : ℝ) ^ N) +
      (Fintype.card X : ℝ) ^ 2 * (7 / 8 : ℝ) ^ N < 1) :
    ∃ W : Fin N → Fin T → Bool × Fin L,
      (∀ x, x ≠ 0 → w ≤ (univ.filter fun k => mixVal T (Zmap x) (W k) = 1).card) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → ∃ k, mixVal T (Zmap x) (W k) = 1 ∧ mixVal T (Zmap y) (W k) = 1 := by
  classical
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  by_contra hcon
  push Not at hcon
  set Ω := Fin T → Bool × Fin L with hΩdef
  -- single-bit and pair probabilities
  have hone : ∀ x, x ≠ 0 → (3 : ℝ) / 8 * Fintype.card Ω ≤
      (univ.filter fun ω : Ω => mixVal T (Zmap x) ω = 1).card := by
    intro x hx
    rw [one_count, card_mix]
    have := S_le (T := T) (Zmap x) hL (hZ x hx)
    push_cast
    linarith
  have hpair : ∀ x y, x ≠ 0 → y ≠ 0 → (1 : ℝ) / 8 * Fintype.card Ω ≤
      (univ.filter fun ω : Ω => mixVal T (Zmap x) ω = 1 ∧ mixVal T (Zmap y) ω = 1).card := by
    intro x y hx hy
    rw [pair_count, card_mix]
    have h1 := S_le (T := T) (Zmap x) hL (hZ x hx)
    have h2 := S_le (T := T) (Zmap y) hL (hZ y hy)
    have h3 := S_nonneg (T := T) (Zmap x + Zmap y)
    push_cast
    linarith
  let B1 : X → Finset (Fin N → Ω) := fun x =>
    univ.filter fun W => (univ.filter fun k => mixVal T (Zmap x) (W k) = 1).card < w
  let B2 : X × X → Finset (Fin N → Ω) := fun p =>
    univ.filter fun W => ∀ k, ¬ (mixVal T (Zmap p.1) (W k) = 1 ∧ mixVal T (Zmap p.2) (W k) = 1)
  have hcover : (univ : Finset (Fin N → Ω)) ⊆
      (univ.filter fun x : X => x ≠ 0).biUnion B1 ∪
      (univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0).biUnion B2 := by
    intro W _
    by_cases h1 : ∀ x, x ≠ 0 → w ≤ (univ.filter fun k => mixVal T (Zmap x) (W k) = 1).card
    · obtain ⟨x, y, hx, hy, hxy⟩ := hcon W h1
      refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(x, y), ⟨hx, hy⟩, ?_⟩
      simp only [B2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun k hk => hxy k hk.1 hk.2
    · push Not at h1
      obtain ⟨x, hx, hlt⟩ := h1
      refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, by simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt⟩
  have hB1 : ∀ x, x ≠ 0 → (B1 x).card ≤ (2 : ℝ) ^ w * (13 / 16 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N := by
    intro x hx
    exact weight_tail (fun _ ω => mixVal T (Zmap x) ω = 1) (fun _ => hone x hx) w
  have hB2 : ∀ p : X × X, p.1 ≠ 0 → p.2 ≠ 0 → (B2 p).card ≤
      (7 / 8 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N := by
    intro p h1 h2
    have := none_tail (N := N) (fun _ ω => mixVal T (Zmap p.1) ω = 1 ∧ mixVal T (Zmap p.2) ω = 1) (1 / 8)
      (fun _ => hpair p.1 p.2 h1 h2)
    rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at this
    exact this
  have hΩp : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ N := by
    have : 0 < Fintype.card Ω := Fintype.card_pos
    positivity
  have hcard : ((univ : Finset (Fin N → Ω)).card : ℝ) = (Fintype.card Ω : ℝ) ^ N := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; push_cast; rfl
  have h1 : ((univ.filter fun x : X => x ≠ 0).biUnion B1).card ≤
      ∑ x ∈ univ.filter fun x : X => x ≠ 0, (B1 x).card := Finset.card_biUnion_le
  have h2 : ((univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0).biUnion B2).card ≤
      ∑ p ∈ univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0, (B2 p).card := Finset.card_biUnion_le
  have h3 : (((univ.filter fun x : X => x ≠ 0).biUnion B1).card : ℝ) ≤
      (Fintype.card X : ℝ) * ((2 : ℝ) ^ w * (13 / 16 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N) := by
    calc _ ≤ ((∑ x ∈ univ.filter fun x : X => x ≠ 0, (B1 x).card : ℕ) : ℝ) := by exact_mod_cast h1
      _ = ∑ x ∈ univ.filter fun x : X => x ≠ 0, ((B1 x).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ _x ∈ univ.filter fun x : X => x ≠ 0,
          ((2 : ℝ) ^ w * (13 / 16 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N) :=
          Finset.sum_le_sum fun x hx => hB1 x (by simpa using hx)
      _ ≤ (Fintype.card X : ℝ) * ((2 : ℝ) ^ w * (13 / 16 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Finset.card_le_univ _
  have h4 : (((univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0).biUnion B2).card : ℝ) ≤
      (Fintype.card X : ℝ) ^ 2 * ((7 / 8 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N) := by
    calc _ ≤ ((∑ p ∈ univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0, (B2 p).card : ℕ) : ℝ) := by
          exact_mod_cast h2
      _ = ∑ p ∈ univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0, ((B2 p).card : ℝ) := by
          push_cast; rfl
      _ ≤ ∑ _p ∈ univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0,
          ((7 / 8 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N) :=
          Finset.sum_le_sum fun p hp => hB2 p (by simpa using (Finset.mem_filter.mp hp).2.1)
            (by simpa using (Finset.mem_filter.mp hp).2.2)
      _ ≤ (Fintype.card X : ℝ) ^ 2 * ((7 / 8 : ℝ) ^ N * (Fintype.card Ω : ℝ) ^ N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0).card ≤ Fintype.card X ^ 2 := by
            calc _ ≤ (univ : Finset (X × X)).card := Finset.card_le_univ _
              _ = _ := by rw [Finset.card_univ, Fintype.card_prod, sq]
          exact_mod_cast this
  have h5 : ((univ : Finset (Fin N → Ω)).card : ℝ) ≤
      (((univ.filter fun x : X => x ≠ 0).biUnion B1).card : ℝ) +
      (((univ.filter fun p : X × X => p.1 ≠ 0 ∧ p.2 ≠ 0).biUnion B2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  rw [hcard] at h5
  nlinarith

theorem wiring_numeric (a : ℕ) (ha : 1 ≤ a) :
    ((2 : ℝ) ^ a) * (2 ^ (8 * a) * (13 / 16 : ℝ) ^ (64 * a)) +
      ((2 : ℝ) ^ a) ^ 2 * (7 / 8 : ℝ) ^ (64 * a) < 1 := by
  have h1 : ((2 : ℝ) ^ a) * (2 ^ (8 * a) * (13 / 16 : ℝ) ^ (64 * a)) =
      (512 * (13 / 16 : ℝ) ^ 64) ^ a := by
    have e1 : (2 : ℝ) ^ (8 * a) = (2 ^ 8) ^ a := pow_mul 2 8 a
    have e2 : (13 / 16 : ℝ) ^ (64 * a) = ((13 / 16) ^ 64) ^ a := pow_mul _ 64 a
    rw [e1, e2]
    have e3 : (512 : ℝ) = 2 * 2 ^ 8 := by norm_num
    rw [e3, mul_pow, mul_pow]
    ring
  have h2 : ((2 : ℝ) ^ a) ^ 2 * (7 / 8 : ℝ) ^ (64 * a) = (4 * (7 / 8 : ℝ) ^ 64) ^ a := by
    have e2 : (7 / 8 : ℝ) ^ (64 * a) = ((7 / 8) ^ 64) ^ a := pow_mul _ 64 a
    rw [e2, mul_pow, ← pow_mul, ← pow_mul]
    have e3 : (2 : ℝ) ^ (a * 2) = 4 ^ a := by rw [mul_comm, pow_mul]; norm_num
    rw [e3]
  have b1 : (512 * (13 / 16 : ℝ) ^ 64) ≤ 1 / 4 := by norm_num
  have b2 : (4 * (7 / 8 : ℝ) ^ 64) ≤ 1 / 4 := by norm_num
  have p1 : (512 * (13 / 16 : ℝ) ^ 64) ^ a ≤ (1 / 4 : ℝ) ^ a :=
    pow_le_pow_left₀ (by positivity) b1 a
  have p2 : (4 * (7 / 8 : ℝ) ^ 64) ^ a ≤ (1 / 4 : ℝ) ^ a :=
    pow_le_pow_left₀ (by positivity) b2 a
  have p3 : (1 / 4 : ℝ) ^ a ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ a ≤ (1 / 4) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 1 / 4 := by norm_num
  rw [h1, h2]
  linarith

end DenseMcsp
