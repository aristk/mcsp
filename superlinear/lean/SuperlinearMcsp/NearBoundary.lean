/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CountRare

namespace SuperlinearMcsp.NearBoundary

/-- Nat-floor bounds in the form used for the table width and filler count. -/
theorem nat_floor_sandwich (x : ℝ) (hx : 0 ≤ x) :
    x - 1 ≤ (Nat.floor x : ℝ) ∧ (Nat.floor x : ℝ) ≤ x := by
  have h₁ : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
  have h₂ : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
  constructor <;> linarith

def transmittedBits (k w : ℕ) : ℝ := (k : ℝ) * (w : ℝ)

def usedBits (k w F : ℕ) : ℝ := transmittedBits k w + (F : ℝ)

set_option maxHeartbeats 1000000
/-- Finite bookkeeping for the restriction near either boundary. The hypotheses
`hwlo` and `hwhi`, and `hflo` and `hfhi`, are the Nat-floor sandwiches. -/
theorem restriction_bookkeeping
    (n : ℕ) (N c m lam ε : ℝ) (k w F b : ℕ) (overhead : ℝ)
    (hN : N = (2 : ℝ) ^ n) (hn : 1 ≤ n)
    (hm : 0 < m) (hmc : m ≤ c) (hm1 : m ≤ 1 - c)
    (hlam : 0 < lam) (hlammax : lam ≤ 1 / 32) (hε : 16 * lam ≤ ε)
    (hklo : lam * m * N / (2 * n) ≤ (k : ℝ))
    (hkhi : (k : ℝ) ≤ lam * m * N / n)
    (hwlo : (1 - 3 * lam) * m * N / (k : ℝ) - 1 ≤ (w : ℝ))
    (hwhi : (w : ℝ) ≤ (1 - 3 * lam) * m * N / (k : ℝ))
    (hflo : (c - m) * N - 1 ≤ (F : ℝ))
    (hfhi : (F : ℝ) ≤ (c - m) * N)
    (hover : overhead ≤ lam * m * N)
    (hbn : (b : ℝ) * n ≤ (c + lam * m) * N)
    (h8b : 8 * (b : ℝ) + (k : ℝ) + 1 ≤ 2 * lam * m * N) :
      usedBits k w F + transmittedBits k w ≤ N ∧
      m * N / 2 ≤ transmittedBits k w ∧
      usedBits k w F ≤ (c - 3 * lam * m) * N ∧
      n / (2 * lam) ≤ (w : ℝ) ∧ (w : ℝ) ≤ 2 * n / lam ∧
      usedBits k w F + (k : ℝ) * n + overhead ≤ c * N ∧
      (n + 8) * (b : ℝ) ≤ (F : ℝ) + (1 + ε / 2) * transmittedBits k w := by
  subst N
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN0 : 0 < (2 : ℝ) ^ n := by positivity
  have hmN : 0 < m * (2 : ℝ) ^ n := mul_pos hm hN0
  have hlamsmall : 1 - 3 * lam > 0 := by nlinarith [hlammax]
  have hlamcoef : 0 ≤ 1 - 3 * lam ∧ 1 - 3 * lam ≤ 1 := by constructor <;> linarith
  have hkposR : 0 < (k : ℝ) := by
    have hpos : 0 < lam * m * (2 : ℝ) ^ n / (2 * n) := by positivity
    linarith [hklo]
  have hkpos : 0 < k := by exact_mod_cast hkposR
  have hkne : (k : ℝ) ≠ 0 := ne_of_gt hkposR
  have hlamne : lam ≠ 0 := ne_of_gt hlam
  have hkSmall : (k : ℝ) * n ≤ lam * m * (2 : ℝ) ^ n := by
    exact (le_div_iff₀ hn0).mp (by simpa using hkhi)
  have hkLarge : lam * m * (2 : ℝ) ^ n ≤ (k : ℝ) * (2 * n) := by
    exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * n)).mp (by simpa using hklo)
  let p : ℝ := (1 - 3 * lam) * m * (2 : ℝ) ^ n
  let T : ℝ := (k : ℝ) * (w : ℝ)
  let M : ℝ := T + (F : ℝ)
  have hratioLower : (1 - 3 * lam) * n / lam ≤ p / (k : ℝ) := by
    apply (le_div_iff₀ hkposR).2
    have hcross : (1 - 3 * lam) * (n * (k : ℝ)) ≤
        (1 - 3 * lam) * (lam * m * (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hkSmall) hlamcoef.1
    field_simp [hlamne]
    nlinarith [hcross]
  have hratioUpper : p / (k : ℝ) ≤ 2 * n / lam := by
    apply (div_le_iff₀ hkposR).2
    have hcross : p * lam ≤ 2 * n * (k : ℝ) := by
      have hfactor : p * lam ≤ lam * m * (2 : ℝ) ^ n := by
        dsimp [p]
        nlinarith [hlamcoef]
      nlinarith [hfactor, hkLarge]
    field_simp [hlamne]
    nlinarith [hcross]
  have hwLower : n / (2 * lam) ≤ (w : ℝ) := by
    have hgap : n / (2 * lam) + 1 ≤ (1 - 3 * lam) * n / lam := by
      have hfac : 0 < 1 - 6 * lam := by nlinarith [hlammax]
      have hmul : 1 - 6 * lam ≤ n * (1 - 6 * lam) := by
        calc
          1 - 6 * lam = 1 * (1 - 6 * lam) := by ring
          _ ≤ n * (1 - 6 * lam) := mul_le_mul_of_nonneg_right hnR (le_of_lt hfac)
      field_simp [hlamne]
      nlinarith [hmul, hlammax]
    have hfloor : p / (k : ℝ) - 1 ≤ (w : ℝ) := hwlo
    dsimp [p] at hratioLower hratioUpper
    linarith [hratioLower]
  have hwUpper : (w : ℝ) ≤ 2 * n / lam := le_trans hwhi hratioUpper
  have hTupper : T ≤ p := by
    calc
      T ≤ (k : ℝ) * (p / (k : ℝ)) := by
        dsimp [T]
        exact mul_le_mul_of_nonneg_left hwhi (le_of_lt hkposR)
      _ = p := by field_simp [hkne]
  have hTlower : p - (k : ℝ) ≤ T := by
    have hfloor : p / (k : ℝ) - 1 ≤ (w : ℝ) := hwlo
    have hmul := mul_le_mul_of_nonneg_left hfloor (le_of_lt hkposR)
    dsimp [T]
    have hcancel : (p / (k : ℝ)) * (k : ℝ) = p := by field_simp [hkne]
    linarith [hmul, hcancel]
  have hFfloorLo : (c - m) * (2 : ℝ) ^ n - 1 ≤ (F : ℝ) := hflo
  have hFfloorHi : (F : ℝ) ≤ (c - m) * (2 : ℝ) ^ n := hfhi
  have hcplusm : c + m ≤ 1 := by linarith [hm1]
  have hMupper : M ≤ (c - 3 * lam * m) * (2 : ℝ) ^ n := by
    dsimp [M]
    linarith [hTupper, hFfloorHi]
  have hTlarge : m * (2 : ℝ) ^ n / 2 ≤ T := by
    have hkLEkn : (k : ℝ) ≤ (k : ℝ) * n := by
      calc
        (k : ℝ) = (k : ℝ) * 1 := by ring
        _ ≤ (k : ℝ) * n := mul_le_mul_of_nonneg_left hnR (le_of_lt hkposR)
    have hkLE : (k : ℝ) ≤ lam * m * (2 : ℝ) ^ n := by
      exact le_trans hkLEkn (by simpa [mul_comm] using hkSmall)
    have hmain : (1 - 4 * lam) * (m * (2 : ℝ) ^ n) ≤ T := by
      dsimp [T, p] at hTlower ⊢
      nlinarith [hTlower, hkLE]
    nlinarith [hmain, hlammax, hmN]
  have hMplusT : M + T ≤ (2 : ℝ) ^ n := by
    have hcoef : c + m - 6 * lam * m ≤ 1 := by nlinarith [hcplusm, hlam, hm]
    have hsum : (c + m - 6 * lam * m) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
      calc
        (c + m - 6 * lam * m) * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hcoef (le_of_lt hN0)
        _ = (2 : ℝ) ^ n := by ring
    linarith [hMupper, hTupper, hsum]
  have hOverBudget : M + (k : ℝ) * n + overhead ≤ c * (2 : ℝ) ^ n := by
    have hpre : M + (k : ℝ) * n + overhead ≤
        (c - 3 * lam * m) * (2 : ℝ) ^ n +
          lam * m * (2 : ℝ) ^ n + lam * m * (2 : ℝ) ^ n := by
      linarith [hMupper, hkSmall, hover]
    have hreduce : (c - 3 * lam * m) * (2 : ℝ) ^ n +
        lam * m * (2 : ℝ) ^ n + lam * m * (2 : ℝ) ^ n =
        (c - lam * m) * (2 : ℝ) ^ n := by ring
    have hpre' : M + (k : ℝ) * n + overhead ≤
        (c - lam * m) * (2 : ℝ) ^ n := hpre.trans_eq hreduce
    have hnonneg : 0 ≤ lam * m * (2 : ℝ) ^ n := by positivity
    nlinarith [hpre', hnonneg]
  have hcountUpper : (n + 8) * (b : ℝ) ≤
      (c + 3 * lam * m) * (2 : ℝ) ^ n - (k : ℝ) - 1 := by
    have hnB : n * (b : ℝ) ≤ (c + lam * m) * (2 : ℝ) ^ n := by
      simpa [mul_comm] using hbn
    have h8 : 8 * (b : ℝ) ≤ 2 * lam * m * (2 : ℝ) ^ n - (k : ℝ) - 1 := by linarith [h8b]
    calc
      (n + 8) * (b : ℝ) = n * (b : ℝ) + 8 * (b : ℝ) := by ring
      _ ≤ ((c + lam * m) * (2 : ℝ) ^ n) +
          (2 * lam * m * (2 : ℝ) ^ n - (k : ℝ) - 1) := add_le_add hnB h8
      _ = (c + 3 * lam * m) * (2 : ℝ) ^ n - (k : ℝ) - 1 := by ring
  have hepsMargin : 0 ≤ ε / 2 * (1 - 4 * lam) - 6 * lam := by
    have hfac : 0 ≤ 1 - 4 * lam := by nlinarith [hlammax]
    have hscaled : 8 * lam * (1 - 4 * lam) ≤ ε / 2 * (1 - 4 * lam) :=
      mul_le_mul_of_nonneg_right (by linarith [hε]) hfac
    have hlamsq : lam * lam ≤ lam / 32 := by
      have h := mul_le_mul_of_nonneg_right hlammax (le_of_lt hlam)
      nlinarith [h]
    have hbase : 6 * lam ≤ 8 * lam * (1 - 4 * lam) := by
      nlinarith [hlamsq]
    linarith [hscaled, hbase]
  have hkLEkn : (k : ℝ) ≤ (k : ℝ) * n := by
    calc
      (k : ℝ) = (k : ℝ) * 1 := by ring
      _ ≤ (k : ℝ) * n := mul_le_mul_of_nonneg_left hnR (le_of_lt hkposR)
  have hkLE : (k : ℝ) ≤ lam * m * (2 : ℝ) ^ n :=
    le_trans hkLEkn (by simpa [mul_comm] using hkSmall)
  have hTcount :
      (c - m) * (2 : ℝ) ^ n - 1 + (1 + ε / 2) * (p - (k : ℝ)) ≥
        (c + 3 * lam * m) * (2 : ℝ) ^ n - (k : ℝ) - 1 := by
    have hkterm : ε / 2 * (k : ℝ) ≤ ε / 2 * (lam * m * (2 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left hkLE (by linarith [hε, hlam])
    have hmNnonneg : 0 ≤ m * (2 : ℝ) ^ n := le_of_lt hmN
    have hdiff : 0 ≤
        m * (2 : ℝ) ^ n * (ε / 2 * (1 - 3 * lam) - 6 * lam) - ε / 2 * (k : ℝ) := by
      calc
        0 ≤ m * (2 : ℝ) ^ n * (ε / 2 * (1 - 4 * lam) - 6 * lam) :=
          mul_nonneg hmNnonneg hepsMargin
        _ = m * (2 : ℝ) ^ n * (ε / 2 * (1 - 3 * lam) - 6 * lam) -
            ε / 2 * (lam * m * (2 : ℝ) ^ n) := by ring
        _ ≤ m * (2 : ℝ) ^ n * (ε / 2 * (1 - 3 * lam) - 6 * lam) -
            ε / 2 * (k : ℝ) := by linarith [hkterm]
    have hdiffEq :
        m * (2 : ℝ) ^ n * (ε / 2 * (1 - 3 * lam) - 6 * lam) - ε / 2 * (k : ℝ) =
          (c - m) * (2 : ℝ) ^ n - 1 + (1 + ε / 2) * (p - (k : ℝ)) -
            ((c + 3 * lam * m) * (2 : ℝ) ^ n - (k : ℝ) - 1) := by
      dsimp [p]
      ring
    linarith [hdiffEq, hdiff]
  have hcount : (n + 8) * (b : ℝ) ≤ (F : ℝ) + (1 + ε / 2) * T := by
    calc
      (n + 8) * (b : ℝ) ≤ (c + 3 * lam * m) * (2 : ℝ) ^ n - (k : ℝ) - 1 := hcountUpper
      _ ≤ (F : ℝ) + (1 + ε / 2) * T := by
        have hfactor : 0 ≤ 1 + ε / 2 := by linarith [hε, hlam]
        have hTfloor := mul_le_mul_of_nonneg_left hTlower hfactor
        have hsum := add_le_add hFfloorLo hTfloor
        linarith [hcountUpper, hTcount, hsum]
  refine ⟨?_, ?_, hMupper, hwLower, hwUpper, hOverBudget, hcount⟩
  · exact hMplusT
  · exact hTlarge

end SuperlinearMcsp.NearBoundary
