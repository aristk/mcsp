/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassScale
import SuperlinearMcsp.ClassSparse

/-!
# Applying the sparse bound to the shorter list of row classes
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open Claims (lam lam_pos)

set_option exponentiation.threshold 300

variable {n q : ℕ} {c m : ℝ}

/-- The size of the sparse input is exactly the original list length.
The counted filler is picked before instantiating the parity probe. -/
theorem Shape.restrict {idx₀ : Fin (2^n) ≃ Bits n} {V : Circuit (2^n+q)}
    {A : Finset (Table n)} (u : Shape n c m) (hc : A.card ≤ 2^volumeBits n c m)
    (hv : Covers idx₀ V (limit n c) (lower n c) (pattern n c m) (ZeroAfter (span n c m)) A) :
    ∃ (a d : ℕ) (p : ParityProbe (2^a*(2^d*u.w))),
      n/2 ≤ a ∧ 2^d ≤ n.log2 ∧ u.h = a+d ∧ p.cost ≤ q+V.cost ∧ p.Admits (2^a) (2^d*u.w) := by
  obtain ⟨a,d,e,idx,ha,hg,hh,hs⟩ := u.plan.synthesize (Nat.add_sub_of_le u.high) u.room
  rw [pattern,span,← u.rows,← u.width,← u.tail,two_mul] at hv
  unfold volumeBits at hc
  rw [← u.rows,← u.width,← u.tail] at hc
  obtain ⟨p,hp,hgood⟩ := project_counted e hs u.room hc hv
  exact ⟨a,d,p,ha,hg,hh,hp,hgood⟩

/-- Only the YES promise has a depth bound. On NO instances only the
pins in the initial segment are free. The allowed set can be chosen
after the thresholds have been fixed. -/
def Uniform (σ : ℝ) : Prop :=
  ∃ B N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c m : ℝ,
    0 < m → m ≤ c → m ≤ 1-c → (B : ℝ)*n.log2 ≤ m*n →
    Nonempty (Shape n c m) ∧
    ∀ A : Finset (Table n), A.card ≤ 2^volumeBits n c m →
    ∀ q : ℕ, ∀ (idx : Fin (2^n) ≃ Bits n) (V : Circuit (2^n+q)),
      Covers idx V (limit n c) (lower n c) (pattern n c m) (ZeroAfter (span n c m)) A →
        lam/64*m*(2:ℝ)^n*(n:ℝ)^σ ≤ ((q+V.cost : ℕ) : ℝ)

set_option maxRecDepth 4096 in
theorem uniform {d : ℕ} (hd : 0 < d) (hs : ParityProbe.SparseAt (d:ℝ)⁻¹) :
    Uniform ((2*(d:ℝ))⁻¹) := by
  obtain ⟨H,hrel⟩ := hs
  obtain ⟨B,N₁,h₁⟩ := shapes
  obtain ⟨N₂,h₂⟩ := transfer hd
  refine ⟨B,N₁+N₂+2*H,?_⟩
  intro n hn c m hm hmc hm' hmargin
  obtain ⟨u⟩ := h₁ n (by omega) c m hm hmc hm' hmargin
  refine ⟨⟨u⟩,?_⟩
  intro A hA q idx V hv
  obtain ⟨a,i,p,hhalf,hg,hhi,hp,hgood⟩ := u.restrict hA hv
  have ha : a ≤ n := (Nat.le_add_right a i).trans (hhi ▸ u.high)
  have hreg : 2^267*a ≤ 2^i*u.w :=
    ((Nat.mul_le_mul_left _ ha).trans u.wide).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hpow : 2^u.h = 2^a*2^i := by rw [hhi,pow_add]
  have hy : (2:ℝ)^a*((2^i*u.w:ℕ):ℝ) ≤ m*2^n := by
    have ht := u.size
    rw [hpow,Nat.cast_mul,mul_assoc] at ht
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using ht
  have hx : lam*m*2^n/(2*n) ≤ (2:ℝ)^a*((2^i:ℕ):ℝ) := by
    have hlo := u.row_count
    rw [hpow] at hlo
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using hlo
  have hh := hrel a _ _ (by omega) rfl hreg p hgood
  have hh' : (2:ℝ)^a*(a:ℝ)^(1+(d:ℝ)⁻¹) ≤ (p.cost : ℝ)+(2:ℝ)^a*((2^i*u.w:ℕ):ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using hh
  exact (h₂ n a (2^i) (2^i*u.w) p.cost (by omega) hhalf hg m hm hx hy hh').trans
    (by exact_mod_cast hp)

end SuperlinearMcsp.RowClass
