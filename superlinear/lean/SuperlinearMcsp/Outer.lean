/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Endpoint
import SuperlinearMcsp.BoundaryTransfer
import SuperlinearMcsp.ColumnBounds
import SuperlinearMcsp.ColumnUpper

/-!
# Reduction of the deterministic theorem to the sparse lower bound

The exponent, length threshold and coefficient may all come from an
arbitrary proof of the ordinary-circuit case of Lemma 2. They are the only
open mathematical input to this implication.
-/

namespace SuperlinearMcsp.Outer

open Claims BoundaryTransfer BoundaryScale

set_option exponentiation.threshold 300
set_option maxRecDepth 4096

theorem upper :
    ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c : ℝ, InnerUpperAt n K c := by
  obtain ⟨K, N, bank⟩ := ColumnBounds.column_bounds
  refine ⟨K, max 1 N, ?_⟩
  intro n hn c h k w F hk hh hw hr hc hb
  subst k
  obtain ⟨a, b, g, l, hab, hroom, hg⟩ :=
    bank n h (n - h) w F (by omega) (by omega) hr hw hc
  exact ColumnUpper.at_floor (by omega) (by omega : a + b + (n - h) = n)
    (by rw [hab]) hroom hc hg hb

/-- A dyadic hypothesis retains its full reciprocal exponent. -/
theorem uniform_at {d h₀ : ℕ} (hd : 0 < d) (rel : Discrete d h₀) :
    UniformAt (d : ℝ)⁻¹ := by
  obtain ⟨K, Nu, hup⟩ := upper
  obtain ⟨B, hB⟩ := exists_nat_gt ((32 + (K : ℝ)) / lam)
  obtain ⟨t, ht⟩ := exists_nat_gt (8 / lam)
  have hb : 32 + (K : ℝ) ≤ lam * B := by
    simpa [mul_comm] using ((div_lt_iff₀ lam_pos).mp hB).le
  have ht' : 8 ≤ lam * (↑(1 : ℕ) : ℝ) * t := by
    simpa [mul_comm] using ((div_lt_iff₀ lam_pos).mp ht).le
  obtain ⟨N, lower⟩ :=
    outer_lower_bound_eventually K B d 1 t lam hd lam_pos small rfl hb ht'
  refine ⟨B, max 1 (max N (max Nu (2 * h₀))), ?_⟩
  intro n hn c m hm hmc hm₁ hmargin idx outer hsolves
  have hh : ∀ h k w : ℕ, n / 2 + 1 ≤ h → h ≤ n → k = 2 ^ h →
      (n : ℝ) / (2 * lam) ≤ w → SparseRelationAt d 1 h k w := by
    intro h k w hlow hhigh hk hw R hperm hcard
    rw [one_mul]
    exact rel h k w (by omega) hk (enough n h w hhigh hw) R ⟨hperm, hcard⟩
  have hbound := lower n (by omega) c m hm hmc hm₁ hmargin idx outer hsolves
    (hup n (by omega) c) hh
  refine le_trans ?_ hbound
  have hpos : 0 < lam := lam_pos
  calc
    _ ≤ lam / 32 * m * (2 : ℝ) ^ n * (2 * (dyadicScale d n : ℝ)) :=
      mul_le_mul_of_nonneg_left (Roots.dyadic (by omega : 0 < n) hd).2 (by positivity)
    _ = _ := by push_cast; ring

theorem uniform (sparse : Sparse) : Uniform := by
  obtain ⟨d,h₀,hd,rel⟩ := discrete sparse
  exact ⟨(d : ℝ)⁻¹,by positivity,uniform_at hd rel⟩

/-- Theorem 1 given the ordinary-circuit case of Lemma 2. -/
theorem main_of_sparse (sparse : Sparse) : Fixed := fixed (uniform sparse)

/-- The same input yields a power saving for every inverse-power margin
smaller than the available exponent. -/
theorem near_of_sparse (sparse : Sparse) : Endpoint.Near := Endpoint.near (uniform sparse)

end SuperlinearMcsp.Outer
