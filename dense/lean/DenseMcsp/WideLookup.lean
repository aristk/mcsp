/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideCost
import DenseMcsp.WideFinal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The wide lookup
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

namespace WP

variable {n w v : ℕ} (h : WP n w v)
include h

theorem B_ge_2WU : 2 * (2 ^ v * WUU n w v) ≤ 2 ^ (11 * w) := by
  have h1 := h.UU_le
  have h2 := h.PP_add
  have h3 := h.hnL
  have hv : 2 ^ v ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) h.v_le
  have hL := h.L_ge
  have e : 2 ^ (11 * w) = (2 ^ w) ^ 11 := by rw [← pow_mul]; ring
  rw [e]
  generalize 2 ^ w = X at *
  have hX8 : 12 ≤ X ^ 8 := by
    calc 12 ≤ 2 ^ 128 := by norm_num
      _ ≤ X := hL
      _ ≤ X ^ 8 := Nat.le_self_pow (by norm_num) X
  have hP : WPP w ≤ 3 * X := by omega
  have hU : WUU n w v ≤ 2 * (3 * X * X) := by
    calc WUU n w v ≤ 2 * (WPP w * n) := h1
      _ ≤ 2 * (3 * X * X) := by gcongr
  calc 2 * (2 ^ v * WUU n w v) ≤ 2 * (X * (2 * (3 * X * X))) := by gcongr
    _ = (12 * X ^ 3) := by ring
    _ ≤ (X ^ 8 * X ^ 3) := by gcongr
    _ = X ^ 11 := by ring

theorem B_lt_q : 2 ^ (11 * w) < 2 * wqq n w v * (2 ^ v * WUU n w v) := by
  have hWU : 0 < 2 ^ v * WUU n w v := Nat.mul_pos (by positivity) h.UU_pos
  have h1 : 2 ^ (11 * w) < (2 ^ (11 * w) / (2 ^ v * WUU n w v) + 1) * (2 ^ v * WUU n w v) := by
    have := Nat.lt_mul_div_succ (2 ^ (11 * w)) hWU
    exact lt_of_lt_of_eq this (Nat.mul_comm _ _)
  have h2 := h.B_ge_2WU
  have h3 : 1 ≤ wqq n w v := by
    unfold wqq
    rw [Nat.one_le_div_iff hWU]; omega
  unfold wqq at h3 ⊢
  generalize 2 ^ (11 * w) / (2 ^ v * WUU n w v) = q at *
  nlinarith

theorem hbatch {d : ℕ} (hd2 : 2 ^ (n - 11 * w) ≤ 2 * d) :
    2 ^ w * (Alab w (wl1 n w v) + Alab w (wl1 n w v)) ≤ wqq n w v * (d * (3 * 2 ^ w - 2)) := by
  have hw1 : w ≤ wl1 n w v := by have := h.l2_eq; have := h.w_le_l2; omega
  have a1 := alab_eq hw1
  have hA1 : Alab w (wl1 n w v) ≤ 3 * 2 ^ (wl1 n w v) := by omega
  have hn := h.hnL
  have hl := h.l1_eq
  have hge := h.n_ge
  have hU := h.UU_le
  have hUp := h.UU_pos
  have hF1 := h.B_lt_q
  have e : 2 ^ n = 2 ^ (11 * w) * 2 ^ (n - 11 * w) := by
    rw [← pow_add]; congr 1; omega
  have hD : 2 ^ n < 4 * wqq n w v * d * (2 ^ v * WUU n w v) := by
    rw [e]
    calc 2 ^ (11 * w) * 2 ^ (n - 11 * w) < (2 * wqq n w v * (2 ^ v * WUU n w v)) * 2 ^ (n - 11 * w) :=
          Nat.mul_lt_mul_of_pos_right hF1 (by positivity)
      _ ≤ (2 * wqq n w v * (2 ^ v * WUU n w v)) * (2 * d) := Nat.mul_le_mul_left _ hd2
      _ = 4 * wqq n w v * d * (2 ^ v * WUU n w v) := by ring
  have hF6 : 48 * 2 ^ w * n * 2 ^ (wl1 n w v) * 2 ^ v ≤ 2 ^ n := by
    calc 48 * 2 ^ w * n * 2 ^ (wl1 n w v) * 2 ^ v ≤ 64 * 2 ^ w * 2 ^ w * 2 ^ (wl1 n w v) * 2 ^ v := by
          gcongr; norm_num
      _ = 2 ^ (6 + w + w + wl1 n w v + v) := by
          rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
          simp only [pow_add]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 4 * (2 ^ v * WUU n w v) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  show 2 ^ w * (Alab w (wl1 n w v) + Alab w (wl1 n w v)) * (4 * (2 ^ v * WUU n w v)) ≤
    wqq n w v * (d * WPP w) * (4 * (2 ^ v * WUU n w v))
  calc 2 ^ w * (Alab w (wl1 n w v) + Alab w (wl1 n w v)) * (4 * (2 ^ v * WUU n w v))
      ≤ 2 ^ w * (6 * 2 ^ (wl1 n w v)) * (4 * (2 ^ v * (2 * (WPP w * n)))) := by gcongr; omega
    _ = WPP w * (48 * 2 ^ w * n * 2 ^ (wl1 n w v) * 2 ^ v) := by ring
    _ ≤ WPP w * 2 ^ n := by gcongr
    _ ≤ WPP w * (4 * wqq n w v * d * (2 ^ v * WUU n w v)) := by gcongr
    _ = wqq n w v * (d * WPP w) * (4 * (2 ^ v * WUU n w v)) := by ring

theorem slots_ge : 2 ^ (11 * w) ≤ Fintype.card (Slot w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v)) := by
  have hw1 : w ≤ wl1 n w v := by have := h.l2_eq; have := h.w_le_l2; omega
  have s1 : Fintype.card (Seg w (wl1 n w v)) + WEE w = WPP w * wl1 n w v := card_seg hw1
  have s2 : Fintype.card (Seg w (wl2 n w v)) + WEE w = WPP w * wl2 n w v := card_seg h.w_le_l2
  have s3 : Fintype.card (Seg w (wl1 n w v + w)) + WEE w = WPP w * (wl1 n w v + w) :=
    card_seg (by omega : w ≤ wl1 n w v + w)
  have f1 := h.FF_add hw1
  have f2 := h.FF_add h.w_le_l2
  have f3 := h.FF_add (by omega : w ≤ wl1 n w v + w)
  have c1 : Fintype.card (Seg w (wl1 n w v)) = WFF w (wl1 n w v) := by
    omega
  have c2 : Fintype.card (Seg w (wl2 n w v)) = WFF w (wl2 n w v) := by
    omega
  have c3 : Fintype.card (Seg w (wl1 n w v + w)) = WFF w (wl1 n w v + w) := by
    omega
  rw [card_slot, c1, c2, c3]
  have := h.m_ge
  have := h.q_le
  unfold WUU WVV at *
  omega

theorem wide_lookup {A : Set (Table n)} {k : ℕ} (hs : Store A k)
    (rt : Fin (11 * w) → Table n) (hrt : ∀ t, rt t ∈ A) {d : ℕ}
    (hd : d ≤ 2 ^ (n - 11 * w)) (hd2 : 2 ^ (n - 11 * w) ≤ 2 * d)
    (data : Bits (11 * w) → Fin d → Bool) :
    ∃ c : ℕ, (c : ℝ) ≤ d * ((2 : ℝ) ^ (11 * w) / n) * (1 + ((w : ℝ) + v + 10) / n) +
        2 ^ n / (n : ℝ) ^ 2 ∧
      Store (Set.range (fun (j : Fin d) (x : Bits n) => data (rowAt rt x) j) ∪ A) (k + c) := by
  have hw1 : w ≤ wl1 n w v := by have := h.l2_eq; have := h.w_le_l2; omega
  have hR : wqq n w v + wmm n w v = (wqq n w v + wmm n w v - 1) + 1 := by have := h.m_pos; omega
  have hcard : Fintype.card (Bits (11 * w)) ≤
      Fintype.card (Slot w (wl1 n w v) (wl2 n w v) (wqq n w v) (wmm n w v)) := by
    have : Fintype.card (Bits (11 * w)) = 2 ^ (11 * w) := by simp [Bits]
    rw [this]; exact h.slots_ge
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨_, h.wide_cost_le hd, ?_⟩
  exact wide_core (R := wqq n w v + wmm n w v - 1) hw1 hR hs rt hrt e e.injective data
    (h.hbatch hd2)

end WP

end DenseMcsp
