/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideLookup

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The row lookup of §sec:wide in the form used by the table circuit
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

namespace WP

variable {n w v : ℕ} (h : WP n w v)
include h

theorem wide_store {A : Set (Table n)} {k : ℕ} (hs : Store A k)
    (rt : Fin (11 * w) → Table n) (hrt : ∀ t, rt t ∈ A) {d : ℕ}
    (hd2 : 2 ^ (n - 11 * w) ≤ 2 * d) (data : Bits (11 * w) → Fin d → Bool) :
    Store (Set.range (fun (j : Fin d) (x : Bits n) => data (rowAt rt x) j) ∪ A)
      (k + WCost w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v) (11 * w) d
        (wqq n w v + wmm n w v - 1)) := by
  have hw1 : w ≤ wl1 n w v := by have := h.l2_eq; have := h.w_le_l2; omega
  have hR : wqq n w v + wmm n w v = (wqq n w v + wmm n w v - 1) + 1 := by have := h.m_pos; omega
  have hcard : Fintype.card (Bits (11 * w)) ≤
      Fintype.card (Slot w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v)) := by
    have : Fintype.card (Bits (11 * w)) = 2 ^ (11 * w) := by simp [Bits]
    rw [this]; exact h.slots_ge
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact wide_core (R := wqq n w v + wmm n w v - 1) hw1 hR hs rt hrt e e.injective data
    (h.hbatch hd2)

theorem wide_row {n' a w' : ℕ} (hn' : n' = n) (ha : a = 11 * w) {d : ℕ}
    (hd2 : 2 ^ (n - 11 * w) ≤ 2 * d) (hw' : w' ≤ d) (row : (Fin a → Bool) → Fin w' → Bool)
    {A : Set (Table n')} {k : ℕ} (hs : Store A k) (rt : Fin a → Table n') (hrt : ∀ t, rt t ∈ A) :
    Store (Set.range (fun (j : Fin w') (x : Bits n') => row (fun i => rt i x) j) ∪ A)
      (k + WCost w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v) (11 * w) d
        (wqq n w v + wmm n w v - 1)) := by
  subst hn' ha
  have := h.wide_store hs rt hrt hd2
    (fun rb j => if hj : j.val < w' then row rb ⟨j.val, hj⟩ else false)
  refine this.keep ?_ le_rfl
  rintro f (⟨j, rfl⟩ | hf)
  · refine Or.inl ⟨⟨j.val, lt_of_lt_of_le j.2 hw'⟩, ?_⟩
    funext x
    simp only [j.2, dite_eq_left]
    rfl
  · exact Or.inr hf

theorem rowcost_le {d : ℕ} (hd : d ≤ 2 ^ (n - 11 * w))
    (hdB : (d : ℝ) * 2 ^ (11 * w) ≤ 2 ^ n * (1 - ((w : ℝ) + v + 12) / n)) :
    (WCost w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v) (11 * w) d (wqq n w v + wmm n w v - 1) : ℝ) ≤
      2 ^ n / (n : ℝ) * (1 - 1 / n) := by
  have h1 := h.wide_cost_le hd
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by have := h.n_ge; omega
    exact_mod_cast this
  set a : ℝ := ((w : ℝ) + v + 12) / n with ha
  set b : ℝ := ((w : ℝ) + v + 10) / n with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : b = a - 2 / n := by rw [ha, hb]; field_simp; ring
  have h2 : (d : ℝ) * (2 ^ (11 * w) / n) * (1 + b) ≤ 2 ^ n * (1 - a) / n * (1 + b) := by
    have : (d : ℝ) * (2 ^ (11 * w) / n) = (d * 2 ^ (11 * w)) / n := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact div_le_div_of_nonneg_right hdB hn0.le
  have h3 : (2 : ℝ) ^ n * (1 - a) / n * (1 + b) + 2 ^ n / (n : ℝ) ^ 2 ≤
      2 ^ n / (n : ℝ) * (1 - 1 / n) := by
    have e : (2 : ℝ) ^ n * (1 - a) / n * (1 + b) + 2 ^ n / (n : ℝ) ^ 2 =
        2 ^ n / n * ((1 - a) * (1 + b) + 1 / n) := by field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : (1 - a) * (1 + b) + 1 / (n : ℝ) = 1 - 1 / n - a * b := by
      rw [hab]; ring
    rw [this]
    nlinarith [mul_nonneg ha0 hb0]
  linarith

end WP

end DenseMcsp
