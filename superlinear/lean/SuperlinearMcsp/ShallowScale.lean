/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SliceBounds
import SuperlinearMcsp.ShallowShape

/-!
# Splitting each column in four at the same two floor thresholds
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open BoundaryScale NearBoundary Claims

set_option exponentiation.threshold 300

def lower (n : ℕ) (c : ℝ) := ⌊c * (2 : ℝ)^n / n⌋₊
def upper (n : ℕ) (c m : ℝ) := ⌊(c+lam*m) * (2 : ℝ)^n / n⌋₊

/-- After the split the number of words is 2^h and each word has width w.
The total length, both size thresholds and the filler stay unchanged. -/
structure Slice (n K : ℕ) (c m : ℝ) where
  h : ℕ
  w : ℕ
  F : ℕ
  oldRows : 4*2^h = wordCount n m
  newWidth : w = 4*wordWidth n m
  filler : F = fillerLength n c m
  half : n/2+1 ≤ h
  high : h ≤ n
  gap : n-h ≤ 5*n.log2+2
  wide : n ≤ w
  enough : 2^267*h ≤ w
  room : 2^h*w + F + 2^h*w ≤ 2^n
  allowance : ((2^h*w+F : ℕ) : ℝ) + 8*(2:ℝ)^h*n + (K:ℝ)*n.log2*(2:ℝ)^n/n ≤ c*(2:ℝ)^n
  row_count : (lam/4)*m*(2:ℝ)^n/(2*n) ≤ ((2^h : ℕ) : ℝ)
  width : (w : ℝ) ≤ 2*n/(lam/4)
  large : n+2 ≤ upper n c m
  seven : 7 ≤ upper n c m
  cap : upper n c m*n ≤ 2^n
  volume : upper n c m*n + 8*upper n c m ≤ F + (2^h*w+(2^h*w)/2^264)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem slices (K B : ℕ) (hB : 32 + (K : ℝ) ≤ lam*B) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ c m : ℝ, 0 < m → m ≤ c → m ≤ 1-c →
      (B : ℝ)*n.log2 ≤ m*n → Nonempty (Slice n K c m) := by
  obtain ⟨N₁,h₁⟩ := actual_boundary_shape_eventually K B lam lam_pos Claims.small hB
  obtain ⟨N₂,h₂⟩ := Growth.polylog_absorbed 1 1 16 (by decide)
  refine ⟨max 32 (max N₁ N₂),?_⟩
  intro n hn c m hm hmc hm' hmargin
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨h,k,w,F,b,hhalf,hhigh,hk,hlogEq,hwidthEq,hfillEq,hlo,hhi,hlarge,hseven,hb,hcap,hroom,_,hused,
      hwide,hwidth,_,hcount⟩ := h₁ n (by omega) c m 0 hm hmc hm' hmargin (by positivity)
  have he : b = upper n c m := hb
  rw [he] at hlarge hseven hcap hcount
  obtain ⟨hmargin',hover⟩ := margin_room (by omega : 2 ≤ n) lam_pos hB hmargin
  have hgap := column_length (by omega : 2 ≤ n) hhigh hmargin' hlo hk
  have hlog : n.log2 ≤ n/16 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have := (Nat.le_log2 (by omega : n ≠ 0)).mp (le_refl n.log2)
    simpa using this.trans (le_trans (by simp) (h₂ n (by omega)))
  obtain ⟨j,rfl⟩ : ∃ j, h = j+2 := ⟨h-2,by omega⟩
  have hsplit : k = 2^j * 4 := by rw [hk,pow_add]; rfl
  have hT : 2^j*(4*w) = k*w := by rw [hsplit,mul_assoc]
  have hwc : k = wordCount n m := by rw [wordCount,← hlogEq,hk]
  have hww : w = wordWidth n m := by rw [wordWidth,← hwc]; exact hwidthEq
  have hw := Claims.enough n n w le_rfl hwide
  have wn : n ≤ w := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans hw
  have hkn : (k : ℝ)*n ≤ lam*m*(2:ℝ)^n := (le_div_iff₀ hn').mp hhi
  have hv := counted_volume (lam := lam) rfl hcount
  refine ⟨⟨j,4*w,F,by rw [mul_comm,← hsplit,hwc],congrArg (4*·) hww,hfillEq,by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,
    hlarge,hseven,hcap,by rw [hT]; exact hv⟩⟩
  · have := Nat.mul_le_mul_left (2^267) (by omega : j ≤ n)
    omega
  · rw [hT]
    unfold usedBits transmittedBits at hroom
    exact_mod_cast hroom
  · rw [hT]
    unfold usedBits transmittedBits at hused
    have hkr : (k : ℝ) = (2:ℝ)^j*4 := by exact_mod_cast hsplit
    rw [hkr] at hkn
    rw [Nat.cast_add,Nat.cast_mul,hkr]
    rw [hkr] at hused
    linarith
  · have hkr : (k : ℝ) = (2:ℝ)^j*4 := by exact_mod_cast hsplit
    rw [hkr] at hlo
    rw [Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ = (lam*m*2^n/(2*n))/4 := by ring
      _ ≤ _ := by linarith
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    calc
      _ ≤ 4*(2*n/lam) := by linarith
      _ = _ := by ring

end SuperlinearMcsp.Shallow
