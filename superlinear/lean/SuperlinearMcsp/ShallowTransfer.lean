/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowLayout

/-!
# A common parity reduction for the depth and witness promises
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler BoundaryScale
open Claims (lam lam_pos)

set_option exponentiation.threshold 300

def pattern (n : ℕ) (c m : ℝ) : Table n → Prop :=
  Lists (wordCount n m) (wordWidth n m) (fillerLength n c m)

def span (n : ℕ) (c m : ℝ) :=
  2*(wordCount n m*wordWidth n m)+fillerLength n c m

theorem Slice.realize {n K : ℕ} {c m : ℝ} (z : Slice n K c m)
    (hs : ∀ (π : Equiv.Perm (Fin (2^z.h)))
      (data : Fin (ColumnLayout.columns (2^z.h) z.w z.F) → Fin (2^z.h) → Bool),
      small (lookup (n-z.h) (w := z.w) (F := z.F) π data) (z.h+(n-z.h)+8) (lower n c)) :
    ∃ idx : Fin (2^n) ≃ Bits n, Low idx (2^z.h) z.w z.F (lower n c) (pattern n c m) (ZeroAfter (span n c m)) := by
  obtain ⟨idx,hidx⟩ := low_of_lookup (Nat.add_sub_of_le z.high) z.room hs
  refine ⟨idx,fun f x ↦ ⟨?_,fun hp ↦ ⟨((hidx f x).2 hp).1,?_⟩⟩⟩
  · have he : span n c m = 2^z.h*z.w+2^z.h*z.w+z.F := by
      unfold span
      rw [← z.oldRows,← z.filler,z.newWidth]
      ring
    rw [he]
    exact (hidx f x).1
  have hh := ((hidx f x).2 hp).2
  unfold pattern
  rw [← z.oldRows,← z.filler]
  apply Lists.quarters
  rw [← z.newWidth]
  exact hh

def Synthesis : Prop :=
  ∃ K N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c m : ℝ, ∀ z : Slice n K c m,
    ∃ idx : Fin (2^n) ≃ Bits n, Low idx (2^z.h) z.w z.F (lower n c) (pattern n c m) (ZeroAfter (span n c m))

/-- The same exponent as in the sparse parity bound. Auxiliary bits count
towards cost. For an ordinary circuit set q to zero. -/
def Uniform (σ : ℝ) : Prop :=
  ∃ B N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c m : ℝ,
    0 < m → m ≤ c → m ≤ 1-c → (B : ℝ)*n.log2 ≤ m*n →
    ∀ q : ℕ, ∀ (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
      Solves idx V (lower n c) (upper n c m) (pattern n c m) (ZeroAfter (span n c m)) →
        lam/128*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((q+V.cost : ℕ) : ℝ)

private theorem round_power {d k h w : ℕ} (p : ParityProbe (k*w))
    (hd : 0 < d) (hh : 0 < h)
    (hs : (k : ℝ)*(h:ℝ)^(1+(d:ℝ)⁻¹) ≤ ((p.cost + k*w : ℕ) : ℝ)) :
    1*k*h*dyadicScale d h ≤ p.cost + k*w := by
  rw [Real.rpow_add (by positivity : 0 < (h : ℝ)),Real.rpow_one,← mul_assoc] at hs
  have he := (mul_le_mul_of_nonneg_left (Roots.dyadic hh hd).1
    (by positivity : 0 ≤ (k:ℝ)*h)).trans hs
  rw [one_mul,dyadicScale]
  exact_mod_cast he

set_option maxRecDepth 4096 in
theorem transfer {d : ℕ} (hd : 0 < d) (hr : ParityProbe.SparseAt (d:ℝ)⁻¹)
    (hs : Synthesis) : Uniform (d:ℝ)⁻¹ := by
  obtain ⟨K,Ns,hs⟩ := hs
  obtain ⟨H,hr⟩ := hr
  obtain ⟨B,hB⟩ := exists_nat_gt ((32+(K:ℝ))/lam)
  have he : 32+(K:ℝ) ≤ lam*B := by
    simpa [mul_comm] using ((div_lt_iff₀ lam_pos).mp hB).le
  obtain ⟨Nz,hz⟩ := slices K B he
  have hlam := lam_pos
  have hlam' : 0 < lam/4 := by positivity
  obtain ⟨u,hu⟩ := exists_nat_gt (8/(lam/4))
  have hu' : 8*(↑(1:ℕ) : ℝ) ≤ lam/4*↑(1:ℕ)*u := by
    simpa [mul_comm] using ((div_lt_iff₀ hlam').mp hu).le
  obtain ⟨Nq,hq⟩ := dyadic_relation_outer_eventually d 1 1 u (lam/4) hd hlam' hu'
  refine ⟨B,1+Ns+Nz+Nq+2*H,?_⟩
  intro n hn c m hm hmc hm' hmargin q idx₀ V hV
  obtain ⟨z⟩ := hz n (by omega) c m hm hmc hm' hmargin
  obtain ⟨idx,hidx⟩ := hs n (by omega) c m z
  obtain ⟨f,hf⟩ := choose_counted idx z.room (by omega) z.large z.seven z.cap z.volume
  obtain ⟨p,hp,hgood⟩ := project hidx hV f hf
  have half := z.half
  have hrel := round_power p hd (by omega)
    (hr z.h _ z.w (by omega) rfl z.enough p hgood)
  have hcost := hq n z.h _ z.w p.cost (q+V.cost) m ((2:ℝ)^n) (by omega)
    half hm.le (by positivity) z.row_count z.width hrel (by simpa using hp)
  refine le_trans ?_ hcost
  calc
    _ ≤ lam/128*m*(2:ℝ)^n*(2*(dyadicScale d n : ℝ)) :=
      mul_le_mul_of_nonneg_left (Roots.dyadic (by omega : 0 < n) hd).2 (by positivity)
    _ = _ := by push_cast; ring

end SuperlinearMcsp.Shallow
