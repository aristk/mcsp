/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.PaddedRouting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A finite library for arbitrary integer matrices

The grid has one cell for every ordered pair. For a nonzero matrix the
largest demand is m. We round each demand upwards in units of m / G and
repeat the selected integer template just enough times to cover m.
-/

noncomputable section

namespace SuperlinearMcsp.Templates

open Finset

def copies (a b : ℕ) := (a + b - 1) / b

theorem copies_le {a b k : ℕ} (hb : 0 < b) : copies a b ≤ k ↔ a ≤ b * k := by
  rw [copies, Nat.div_le_iff_le_mul_add_pred hb]
  omega

theorem cover (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ b * copies a b :=
  (copies_le hb).mp le_rfl

theorem overhead (a b : ℕ) : b * copies a b ≤ a + b := by
  rw [copies, Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem count (a : ℕ) {b : ℕ} (hb : 0 < b) : copies a b ≤ a :=
  (copies_le hb).mpr (Nat.le_mul_of_pos_left _ hb)

variable {B : Type*} {G m M : ℕ} {β : ℝ}

/-- The finite type of rounded matrices, including the zero matrix. -/
abbrev Code (G : ℕ) (B : Type*) := B → Fin (G + 1)

def select (G : ℕ) (w : B → ℕ) (hm : 0 < m) (hw : ∀ i, w i ≤ m) : Code G B :=
  fun i ↦ ⟨copies (w i * G) m, Nat.lt_succ_of_le ((copies_le hm).mpr
    (Nat.mul_le_mul_right _ (hw i)))⟩

def entry (a : Code G B) (i : B) : ℝ := ((a i).val : ℝ) / G

theorem capacity (hG : 0 < G) (hm : 0 < m) (hM : 0 < M) {w : B → ℕ} (hw : ∀ i, w i ≤ m)
    (i : B) (t : ℕ) (ht : t * G = (select G w hm hw i).val * M) :
    w i ≤ t * copies m M := by
  apply Nat.le_of_mul_le_mul_right _ hG
  calc
    w i * G ≤ m * (select G w hm hw i).val := cover _ hm
    _ ≤ M * copies m M * (select G w hm hw i).val :=
      Nat.mul_le_mul_right _ (cover _ hM)
    _ = t * copies m M * G := by rw [mul_right_comm t, ht]; ring

theorem entry_le (hG : 0 < G) (a : Code G B) (i : B) : entry a i ≤ 1 := by
  apply (div_le_one (by positivity : 0 < (G : ℝ))).mpr
  exact_mod_cast Nat.le_of_lt_succ (a i).isLt

theorem pointwise (hG : 0 < G) (hm : 0 < m) {w : B → ℕ} (hw : ∀ i, w i ≤ m) (i : B) :
    (m : ℝ) * entry (select G w hm hw) i ≤ (w i : ℝ) + (m : ℝ) / G := by
  have hh : (m : ℝ) * ↑(select G w hm hw i).val ≤ (w i : ℝ) * G + (m : ℝ) := by
    exact_mod_cast overhead (w i * G) m
  have hp : (0 : ℝ) < G := by positivity
  rw [entry, ← mul_div_assoc, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ (ne_of_gt hp)]
  exact hh

theorem pow_two (hβ : β ≤ 2) : (2 : ℝ) ^ β ≤ 4 := by
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ).trans ?_
  norm_num

theorem power_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ β) (hβ : β ≤ 2) :
    (u + v) ^ β ≤ 4 * (u ^ β + v ^ β) := by
  have hn := hu.trans (le_max_left u v)
  calc
    (u + v) ^ β ≤ (2 * max u v) ^ β := Real.rpow_le_rpow (by positivity)
      (by linarith [le_max_left u v, le_max_right u v]) hb
    _ = 2 ^ β * (max u v) ^ β := Real.mul_rpow (by norm_num) hn
    _ ≤ 4 * (u ^ β + v ^ β) := by
      refine mul_le_mul (pow_two hβ) ?_ (Real.rpow_nonneg hn _) (by norm_num)
      rcases le_total u v with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hu _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hv _)

variable [Fintype B]

def energy (β : ℝ) (w : B → ℕ) := ∑ i, (w i : ℝ) ^ β

def norm (β : ℝ) (a : Code G B) := max 1 (∑ i, entry a i ^ β)

theorem norm_le (hG : 0 < G) (hc : Fintype.card B = G) (hβ : 1 ≤ β) (a : Code G B) :
    norm β a ≤ (G : ℝ) := by
  refine max_le (by exact_mod_cast hG) ?_
  calc
    (∑ i, entry a i ^ β) ≤ ∑ _i : B, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      exact (Real.rpow_le_self_of_le_one (by unfold entry; positivity)
        (entry_le hG a i) hβ).trans (entry_le hG a i)
    _ = G := by simp [hc]

theorem normalization (hG : 0 < G) (hc : Fintype.card B = G) (hm : 0 < m)
    {w : B → ℕ} (hw : ∀ i, w i ≤ m) (hw' : ∃ i, w i = m) (hb : 1 ≤ β) (hβ : β ≤ 2) :
    (m : ℝ) ^ β * norm β (select G w hm hw) ≤ 8 * energy β w := by
  have h0 : 0 ≤ β := by linarith
  have hn : (m : ℝ) ^ β ≤ energy β w := by
    obtain ⟨i, hi⟩ := hw'
    rw [← hi, energy]
    exact single_le_sum (f := fun i ↦ (w i : ℝ) ^ β) (fun _ _ ↦ by positivity) (mem_univ i)
  have he : 0 ≤ energy β w := (Real.rpow_nonneg (by positivity) β).trans hn
  have hgg : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have hg : (G : ℝ) * ((m : ℝ) / G) ^ β ≤ energy β w := by
    rw [Real.div_rpow (by positivity) (by positivity)]
    calc
      _ ≤ (G : ℝ) ^ β * ((m : ℝ) ^ β / (G : ℝ) ^ β) :=
        mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hgg hb) (by positivity)
      _ = (m : ℝ) ^ β := mul_div_cancel₀ _ (by positivity)
      _ ≤ energy β w := hn
  rw [norm, mul_max_of_nonneg _ _ (by positivity)]
  refine max_le (by linarith) ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ i, 4 * ((w i : ℝ) ^ β + ((m : ℝ) / G) ^ β) := by
      apply sum_le_sum
      intro i _
      rw [← Real.mul_rpow (by positivity) (by unfold entry; positivity)]
      exact (Real.rpow_le_rpow (by unfold entry; positivity) (pointwise hG hm hw i) h0).trans
        (power_add (by positivity) (by positivity) h0 hβ)
    _ = 4 * (energy β w + (G : ℝ) * ((m : ℝ) / G) ^ β) := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, hc, nsmul_eq_mul, energy]
    _ ≤ 8 * energy β w := by linarith


variable {K : ℝ} {E : Type*} [Fintype E]

/-- Every physical slot has width equal to its one-copy width times the
number of copies. This identity factors the entire power cost. -/
theorem repeated (hM : 0 < M) (n : ℕ) (s : E → ℕ) (β : ℝ) :
    (∑ e, ((s e * n : ℕ) : ℝ) ^ β) =
      ((M : ℝ) * n) ^ β * (∑ e, ((s e : ℝ) / M) ^ β) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hp : (M : ℝ) ≠ 0 := by positivity
  push_cast
  congr 1
  field_simp

theorem repeated_bound (hG : 0 < G) (hc : Fintype.card B = G)
    (hM : 0 < M) (hm : 0 < m) {w : B → ℕ} (hw : ∀ i, w i ≤ m) (hw' : ∃ i, w i = m)
    (hb : 1 ≤ β) (hβ : β ≤ 2) (hk : 0 ≤ K) (s : E → ℕ)
    (hs : (∑ e, ((s e : ℝ) / M) ^ β) ≤ 2 * (K * norm β (select G w hm hw))) :
    (∑ e, ((s e * copies m M : ℕ) : ℝ) ^ β) ≤
      64 * K * energy β w + 2 * K * M ^ β * G := by
  have hb' : (0 : ℝ) ≤ β := by linarith
  have he : 0 ≤ energy β w := by unfold energy; positivity
  have ha : 0 ≤ norm β (select G w hm hw) := le_trans zero_le_one (le_max_left _ _)
  rw [repeated hM]
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity)) ?_
  by_cases h : M ≤ m
  · have hh : (M : ℝ) * copies m M ≤ 2 * (m : ℝ) := by
      exact_mod_cast (show M * copies m M ≤ 2 * m by have := overhead m M; omega)
    have hpow : ((M : ℝ) * copies m M) ^ β ≤ 4 * (m : ℝ) ^ β := by
      refine (Real.rpow_le_rpow (by positivity) hh hb').trans ?_
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_right (pow_two hβ) (by positivity)
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_right hpow (by positivity)) ?_
    have hnorm := normalization hG hc hm hw hw' hb hβ
    linarith only [mul_le_mul_of_nonneg_left hnorm hk]
  · have h1 : copies m M ≤ 1 := (copies_le hM).mpr (by omega)
    have hc1 : (M : ℝ) * copies m M ≤ (M : ℝ) := by
      exact_mod_cast (show M * copies m M ≤ M by simpa using Nat.mul_le_mul_left M h1)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hp := Real.rpow_le_rpow (by positivity) hc1 hb'
    refine le_trans (mul_le_mul_of_nonneg_right hp (by positivity)) ?_
    have hn := norm_le hG hc hb (select G w hm hw)
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ K * (M : ℝ) ^ β by positivity)]

open PaddedRouting

variable {J : Type*} [Fintype J] [Nonempty J]

/-- A single finite library supplies every nonnegative integer demand vector.
The leading factor is independent of the dimension and of the denominator.
The additive constant and the per-copy local storage may depend on the library.
For the zero vector the witness uses no copies. -/
theorem library [Nonempty B] {D : ℕ} (hD : 0 < D) (hc : Fintype.card B = D ^ 2)
    (hb : 1 ≤ β) (hβ : β ≤ 2) (hk : 0 < K)
    {I : Code (D ^ 2) B → Type*} [∀ a, Fintype (I a)]
    (u : (a : Code (D ^ 2) B) → Usage E J B (I a)) (x : (a : Code (D ^ 2) B) → Plan B (I a))
    (hx : ∀ a b i, 0 ≤ x a b i)
    (ht : ∀ a b, ∑ i, x a b i = entry a b)
    (hcost : ∀ a, cost β (u a) (x a) ≤ K * norm β a) :
    ∃ M : ℕ, 0 < M ∧ D ^ 2 ∣ M ∧ ∃ q : (a : Code (D ^ 2) B) → B → Option (I a) → ℕ,
      (∀ a b, (∑ i, q a b i) * D ^ 2 = (a b).val * M) ∧
      ∀ w : B → ℕ, ∃ (a : Code (D ^ 2) B) (n : ℕ),
        n ≤ univ.sup' univ_nonempty w ∧
        (∀ b, w b ≤ (∑ i, q a b i) * n) ∧
        (∑ e, ((bits (u a) e (q a) * n : ℕ) : ℝ) ^ β) ≤
          64 * K * energy β w + 2 * K * M ^ β * ↑(D ^ 2 : ℕ) := by
  classical
  have hp : ∀ a : Code (D ^ 2) B, 0 < K * norm β a :=
    fun a ↦ mul_pos hk (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  obtain ⟨M, hM, hd, q, ht', hs⟩ := discrete (T := I) hD (by linarith : 0 ≤ β) u (fun a b ↦ (a b).val)
    x hx ht (fun a ↦ K * norm β a) hp hcost
  refine ⟨M, hM, hd, q, ht', ?_⟩
  intro w
  let m := univ.sup' univ_nonempty w
  have hw (b : B) : w b ≤ m := le_sup' w (mem_univ b)
  by_cases hm : 0 < m
  · have hw' : ∃ i, w i = m := by
      obtain ⟨i, _, he⟩ := exists_mem_eq_sup' univ_nonempty w
      exact ⟨i, he.symm⟩
    let a := select (D ^ 2) w hm hw
    refine ⟨a, copies m M, count _ hM, ?_, ?_⟩
    · intro b
      exact capacity (by positivity) hm hM hw b _ (ht' a b)
    · exact repeated_bound (by positivity) hc hM hm hw hw' hb hβ hk.le _ (hs a)
  · refine ⟨fun _ ↦ ⟨0, by omega⟩, 0, Nat.zero_le _, fun b ↦ ?_, ?_⟩
    · have := hw b
      omega
    · have hne : β ≠ 0 := by linarith
      simp only [Nat.mul_zero, Nat.cast_zero, Real.zero_rpow hne, sum_const_zero]
      unfold energy
      positivity

end SuperlinearMcsp.Templates
