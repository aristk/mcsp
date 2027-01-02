/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassBudget
import SuperlinearMcsp.ShallowTransfer

/-!
# The actual class parameters, including the reserve for Hamming error
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow BoundaryScale NearBoundary
open Claims (lam lam_pos)

set_option exponentiation.threshold 300

def volumeBits (n : ℕ) (c m : ℝ) :=
  let T := wordCount n m * wordWidth n m
  fillerLength n c m + (T + T/2^264)

structure Shape (n : ℕ) (c m : ℝ) where
  h : ℕ
  w : ℕ
  F : ℕ
  rows : 2^h = wordCount n m
  width : w = wordWidth n m
  tail : F = fillerLength n c m
  high : h ≤ n
  room : 2^h*w+F+2^h*w ≤ 2^n
  wide : 2^267*n ≤ w
  row_count : lam*m*2^n/(2*n) ≤ ((2^h:ℕ):ℝ)
  low : m*2^n/2 ≤ ((2^h*w:ℕ):ℝ)
  size : ((2^h:ℕ):ℝ)*w ≤ m*2^n
  plan : Plan n h (n-h) w F (limit n c) (lower n c)
  large : n+2 ≤ upper n c m
  seven : 7 ≤ upper n c m
  cap : upper n c m*n ≤ 2^n
  count : ((n:ℝ)+8)*upper n c m ≤ F+(1+8*lam)*((2^h*w:ℕ):ℝ)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 4096 in
theorem shapes : ∃ B N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c m : ℝ, 0 < m → m ≤ c → m ≤ 1-c →
    (B : ℝ)*n.log2 ≤ m*n → Nonempty (Shape n c m) := by
  obtain ⟨B,hB⟩ := exists_nat_gt ((32+(↑(42:ℕ):ℝ))/lam)
  have he : 32+(↑(42:ℕ):ℝ) ≤ lam*B := by
    simpa [mul_comm] using ((div_lt_iff₀ lam_pos).mp hB).le
  obtain ⟨N₁,h₁⟩ := actual_boundary_shape_eventually 42 B lam lam_pos Claims.small he
  obtain ⟨N₂,h₂⟩ := large (2^277)
  refine ⟨B,N₁+N₂,?_⟩
  intro n hn c m hm hmc hm' hmargin
  obtain ⟨hn',hlog,hbig⟩ := h₂ n (by omega)
  obtain ⟨h,k,w,F,b,_,hhigh,hk,hlogEq,hwidthEq,hfillEq,hlo,hhi,hlarge,hseven,hb,hcap,hroom,
      htrans,hused,hwide,hwidth,_,hcount⟩ := h₁ n (by omega) c m 0 hm hmc hm' hmargin (by positivity)
  have hwc : k = wordCount n m := by rw [wordCount,← hlogEq,hk]
  have hww : w = wordWidth n m := by rw [wordWidth,← hwc]; exact hwidthEq
  have hf : F = fillerLength n c m := hfillEq
  have hu : b = upper n c m := hb
  obtain ⟨hmn,ho⟩ := margin_room hn' lam_pos he hmargin
  have hgap := column_length hn' hhigh hmn hlo hk
  have ht := volume (hk.symm ▸ Nat.two_pow_pos h : 0 < k) hm hwidthEq
  have hw := Claims.enough n n w le_rfl hwide
  have hw' : n ≤ w := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hw
  rw [hu] at hlarge hseven hcap hcount
  subst k
  have hR : 2^h*w+F+2^h*w ≤ 2^n := by
    unfold usedBits transmittedBits at hroom
    exact_mod_cast hroom
  have hM : ((2^h*w+F : ℕ) : ℝ) ≤ (c-3*lam*m)*2^n := by
    rw [Nat.cast_add,Nat.cast_mul]
    exact hused
  have ho' : 42*(n.log2:ℝ)*2^n/n ≤ lam*m*2^n := by simpa using ho
  have ha := allowance hn' hM hhi ho'
  have hn'' : h+(n-h) = n := Nat.add_sub_of_le hhigh
  obtain ⟨z⟩ := budget hn' hlog hbig hn'' hgap hw' hwidth hR (hm.trans_le hmc) ha
  refine ⟨⟨h,w,F,hwc,hww,hf,hhigh,hR,hw,hlo,?_,ht,z,hlarge,hseven,hcap,?_⟩⟩
  · rw [Nat.cast_mul]
    exact htrans
  · rw [Nat.cast_mul]
    exact hcount

variable {n : ℕ} {c m : ℝ}

theorem Shape.many (u : Shape n c m) (hn : 64 ≤ n) : 2^272 ≤ 2^u.h*u.w := by
  have ht := (Nat.mul_le_mul_left (2^267) hn).trans u.wide
  exact le_trans (by omega : 2^272 ≤ u.w) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem Shape.exact_count (u : Shape n c m) (hn : 0 < n) :
    (Tables.smallTables n (upper n c m)).card ≤ 2^volumeBits n c m := by
  have he : ((n:ℝ)+8)*upper n c m ≤ u.F + (1+8*lam)*transmittedBits (2^u.h) u.w := by
    simpa only [Nat.cast_mul,transmittedBits] using u.count
  unfold volumeBits
  rw [← u.rows,← u.width,← u.tail]
  exact (Tables.count_le n (upper n c m) hn u.large u.seven u.cap).trans
    (Nat.pow_le_pow_right (by decide) (counted_volume (lam := lam) rfl he))

end SuperlinearMcsp.RowClass
