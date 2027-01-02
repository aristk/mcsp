/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.PhysicalBook
import SuperlinearMcsp.TwoScales

/-!
# Fixing the first test, graph and constants (§§12–13)

The degree is the explicit power of two 2^16 B rather than the least
power of two above the physical degree. This leaves extra empty slots.
All choices below are made before the later length is introduced.
-/

noncomputable section

namespace SuperlinearMcsp.FirstScale

open Selection Trigger Price ShiftLeg

variable {H : ℕ}

def factor (H : ℕ) := 2 ^ allowance H

def initial (H : ℕ) := 16 + allowance H

def positions (H : ℕ) := 2 ^ H * 2 ^ H.log2

def consumed (H : ℕ) := H + H.log2 + groupedBits (initial H) (rounds H)

structure Fixed (H : ℕ) where
  large : 2^50 ≤ H.log2
  a : ℕ
  split : a + H.log2 = H
  low : 2^H.log2 ≤ a + H.log2
  high : a + H.log2 < 2 * 2^H.log2
  book : Flow.PhysicalBook low (factor H)

theorem prepare (h : Admissible H) : Nonempty (Fixed H) := by
  have hn : H ≠ 0 := by
    intro he
    have := h.1
    rw [he] at this
    norm_num at this
  let a := H - H.log2
  have hs : a + H.log2 = H := Nat.sub_add_cancel (Nat.log2_le_self H)
  have hlo : 2^H.log2 ≤ a + H.log2 := hs.symm ▸ Nat.log2_self_le hn
  have hhi : a + H.log2 < 2 * 2^H.log2 := by
    rw [hs, Nat.mul_comm, ← pow_succ]
    exact Nat.lt_log2_self
  obtain ⟨b⟩ := Flow.from_feasible (B := factor H) (Nat.two_pow_pos _) hlo hhi.le
    (by rw [hs]; exact h.2)
  exact ⟨⟨h.1,a,hs,hlo,hhi,b⟩⟩

theorem of_test (hh : 2^50 ≤ H.log2) (t : TwoScales.Test H (cap H)) :
    Nonempty (Fixed H) := prepare ⟨hh,t.feasible⟩

theorem factor_pos (H : ℕ) : 1 ≤ factor H := Nat.two_pow_pos _

theorem degree_eq (H : ℕ) : 2 ^ initial H = 2^16 * factor H :=
  pow_add _ _ _

namespace Fixed

variable (b : Fixed H)

theorem site_count : Fintype.card (Site b.a H.log2) = positions H := by
  rw [RouterIndex.dimension, b.split]
  rfl

theorem degree (i : Site b.a H.log2) :
    Flow.endsAt b.book.position i + 1 < 2 ^ initial H := by
  rw [degree_eq]
  exact b.book.degree (factor_pos H) i

theorem contraction (b : Fixed H) :
    degreeBits (initial H) (rounds H) + 1 ≤ H ∧
      ((2 : ℝ) ^ initial H) ^ (beta - 1) * (1 + 2 * (2^100 * (factor H : ℝ))) *
        rho ^ rounds H ≤ 1 / 4 := by
  refine sufficient (B := factor H) b.large ?_ ?_ ?_ (by positivity) le_rfl
  · exact_mod_cast factor_pos H
  · simp [factor]
  · exact_mod_cast (degree_eq H).le

theorem allocation (b : Fixed H) : consumed H ≤ 3 * H :=
  copy_bits b.contraction.1 (Nat.log2_le_self H)

theorem growth (H : ℕ) : positions H ^ 65536 ≤ 2 ^ (2^17 * H) := by
  unfold positions
  rw [← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.log2_le_self H
  omega

theorem eventual (b : Fixed H) (k c : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    1 ≤ n / denominator H ∧
    10 * (consumed H * (n / denominator H)) ≤ n ∧
    c * (positions H ^ 65536) ^ (n / denominator H) * (n + 1) ^ k ≤ 2 ^ (n / 16) := by
  have hh : 1 ≤ H := by
    have := b.large
    have := Nat.log2_le_self H
    omega
  exact alpha_of_scale hh b.allocation (growth H) k c

end Fixed

end SuperlinearMcsp.FirstScale
