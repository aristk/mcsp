/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.NearBoundary
import SuperlinearMcsp.Growth

namespace SuperlinearMcsp.BoundaryScale

open SuperlinearMcsp.NearBoundary

private theorem succ_le_pow_two (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsmall : n + 2 ≤ 2 * (n + 1) := by omega
      calc
        n + 2 ≤ 2 * (n + 1) := hsmall
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

private theorem log2_pos_of_two_le (n : ℕ) (hn : 2 ≤ n) : 1 ≤ Nat.log2 n := by
  by_contra h
  have hz : Nat.log2 n = 0 := by omega
  have hlog := (Nat.log2_eq_iff (by omega : n ≠ 0)).1 hz
  omega

private theorem div_succ_le (a d : ℕ) (hd : 0 < d) :
    (a + 1) / d ≤ a / d + 1 := by
  have ha : a < (a / d + 1) * d := by
    exact (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self (a / d))
  have ha' : a < d * (a / d + 1) := by simpa [Nat.mul_comm] using ha
  have hmul : a + 1 < d * (a / d + 2) := by
    calc
      a + 1 ≤ d * (a / d + 1) := Nat.succ_le_of_lt ha'
      _ < d * (a / d + 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hd
  have hquot : (a + 1) / d < a / d + 2 := by
    apply (Nat.div_lt_iff_lt_mul hd).2
    simpa [Nat.mul_comm] using hmul
  omega

/-- Retain the exact logarithm of the floored real target. -/
theorem dyadic_choice_explicit (B : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hbudget : 32 ≤ lam * (B : ℝ)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ m : ℝ, 0 < m → (B : ℝ) * (Nat.log2 n : ℝ) ≤ m * n →
        ∃ h k : ℕ,
          n / 2 + 1 ≤ h ∧ k = 2 ^ h ∧
          h = (⌊lam * m * (2 : ℝ)^n / n⌋₊).log2 ∧
          lam * m * (2 : ℝ) ^ n / (2 * n) ≤ (k : ℝ) ∧
          (k : ℝ) ≤ lam * m * (2 : ℝ) ^ n / n := by
  rcases SuperlinearMcsp.Growth.polylog_absorbed 1 2 2 (by omega)
      with ⟨Npoly, hpoly⟩
  let n₀ := max 2 Npoly
  refine ⟨n₀, ?_⟩
  intro n hn m hm hmlog
  have hn₂ : 2 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnpoly := hpoly n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hlog : 1 ≤ Nat.log2 n := log2_pos_of_two_le n hn₂
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogR : (1 : ℝ) ≤ (Nat.log2 n : ℝ) := by exact_mod_cast hlog
  have hmnB : (B : ℝ) ≤ m * n := by
    have hB : (B : ℝ) ≤ (B : ℝ) * (Nat.log2 n : ℝ) := by
      nlinarith [hlogR]
    exact le_trans hB hmlog
  let R : ℝ := lam * m * (2 : ℝ) ^ n / n
  have hnSq : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 2) := by
    have hnpolyR : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 2) := by
      have hnpoly' : (n + 1) ^ 2 ≤ 2 ^ (n / 2) := by simpa using hnpoly
      exact_mod_cast hnpoly'
    have hncast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by norm_num
    rw [← hncast] at hnpolyR
    nlinarith [hnpolyR]
  have hqle : n / 2 ≤ n - n / 2 := by omega
  have hpowid : (2 : ℝ) ^ n = (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n - n / 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hpowdiv : (2 : ℝ) ^ (n - n / 2) ≤ (2 : ℝ) ^ n / (n : ℝ) ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).2
    have hcross := mul_le_mul_of_nonneg_right hnSq
      (le_of_lt (by positivity : 0 < (2 : ℝ) ^ (n - n / 2)))
    calc
      (2 : ℝ) ^ (n - n / 2) * (n : ℝ) ^ 2 =
          (n : ℝ) ^ 2 * (2 : ℝ) ^ (n - n / 2) := by ring
      _ ≤ (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n - n / 2) := hcross
      _ = (2 : ℝ) ^ n := hpowid.symm
  have hpowgoal : 2 * (2 : ℝ) ^ (n / 2 + 1) ≤
      lam * (B : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
    have hexp : n / 2 + 2 ≤ n - n / 2 + 5 := by omega
    have hstep : 2 * (2 : ℝ) ^ (n / 2 + 1) ≤ 32 * (2 : ℝ) ^ (n - n / 2) := by
      calc
        2 * (2 : ℝ) ^ (n / 2 + 1) = (2 : ℝ) ^ (n / 2 + 2) := by ring
        _ ≤ (2 : ℝ) ^ (n - n / 2 + 5) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
        _ = 32 * (2 : ℝ) ^ (n - n / 2) := by ring
    have hBpow :
        32 * (2 : ℝ) ^ (n - n / 2) ≤
          lam * (B : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
      calc
        32 * (2 : ℝ) ^ (n - n / 2) ≤
            lam * (B : ℝ) * (2 : ℝ) ^ (n - n / 2) :=
          mul_le_mul_of_nonneg_right hbudget
            (le_of_lt (by positivity : 0 < (2 : ℝ) ^ (n - n / 2)))
        _ ≤ lam * (B : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpowdiv
            (le_of_lt (by positivity : 0 < lam * (B : ℝ)))
    exact le_trans hstep hBpow
  have hRlower : 2 ^ (n / 2 + 1) ≤ R := by
    have hmn : (B : ℝ) / n ≤ m := (div_le_iff₀ hnR).2 (by simpa [mul_comm] using hmnB)
    have hscaled :
        lam * (B : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) ≤ R := by
      dsimp [R]
      have hmul := mul_le_mul_of_nonneg_right hmn
        (le_of_lt (by positivity : 0 < lam * (2 : ℝ) ^ n / n))
      field_simp [ne_of_gt hnR]
      nlinarith [hmul]
    have hpowgoal' : (2 : ℝ) ^ (n / 2 + 1) ≤
        lam * (B : ℝ) * ((2 : ℝ) ^ n / (n : ℝ) ^ 2) := by
      nlinarith [hpowgoal, (by positivity : 0 ≤ (2 : ℝ) ^ (n / 2 + 1))]
    exact le_trans hpowgoal' hscaled
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  let r : ℕ := Nat.floor R
  have hfloorLower : (r : ℝ) ≤ R := Nat.floor_le (le_of_lt hRpos)
  have hfloorUpper : R < (r : ℝ) + 1 := Nat.lt_floor_add_one R
  have hpowFloor : 2 ^ (n / 2 + 1) ≤ r := by
    apply Nat.le_floor
    exact_mod_cast hRlower
  have hrpos : 0 < r := lt_of_lt_of_le (Nat.pow_pos (by omega)) hpowFloor
  let h := Nat.log2 r
  let k := 2 ^ h
  have hh' : n / 2 + 1 ≤ h := (Nat.le_log2 (Nat.ne_of_gt hrpos)).2 hpowFloor
  have hlogBounds := (Nat.log2_eq_iff (Nat.ne_of_gt hrpos)).1 (by rfl : Nat.log2 r = h)
  have hpowh : 2 ^ h ≤ r := hlogBounds.1
  have hkUpper : (k : ℝ) ≤ R := by
    change ((2 ^ h : ℕ) : ℝ) ≤ R
    have hpowhR : ((2 ^ h : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hpowh
    exact le_trans hpowhR hfloorLower
  have hkLower : R / 2 ≤ (k : ℝ) := by
    have hrlt : r < 2 * k := by
      calc
        r < 2 ^ (h + 1) := hlogBounds.2
        _ = 2 * k := by simp [k, Nat.pow_succ, Nat.mul_comm]
    have hrplus : r + 1 ≤ 2 * k := by omega
    have hrplusR : (r : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast hrplus
    have hRltK : R < 2 * (k : ℝ) := lt_of_lt_of_le hfloorUpper hrplusR
    linarith
  refine ⟨h, k, hh', rfl, rfl, ?_, hkUpper⟩
  calc
    lam * m * (2 : ℝ) ^ n / (2 * n) = R / 2 := by
      dsimp [R]
      field_simp [ne_of_gt hnR]
    _ ≤ (k : ℝ) := hkLower

/-- Choose the largest dyadic k below `λ m 2^n/n`. The hypothesis `λ B≥32`
and `m n≥B log₂(n)` ensure `h≥n/2` uniformly in m. -/
theorem dyadic_choice_eventually (B : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hbudget : 32 ≤ lam * (B : ℝ)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ m : ℝ, 0 < m → (B : ℝ) * (Nat.log2 n : ℝ) ≤ m * n →
        ∃ h k : ℕ,
          n / 2 + 1 ≤ h ∧ k = 2 ^ h ∧
          lam * m * (2 : ℝ) ^ n / (2 * n) ≤ (k : ℝ) ∧
          (k : ℝ) ≤ lam * m * (2 : ℝ) ^ n / n := by
  obtain ⟨N,hN⟩ := dyadic_choice_explicit B lam hlam hbudget
  refine ⟨N,?_⟩
  intro n hn m hm hmlog
  obtain ⟨h,k,hh,hk,_,hr⟩ := hN n hn m hm hmlog
  exact ⟨h,k,hh,hk,hr⟩

set_option maxHeartbeats 1000000
/-- The actual floors as well as their bounds, for restrictions on the
particular positive inputs specified in the paper. -/
theorem actual_boundary_shape_eventually (K B : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hlammax : lam ≤ 1 / 32)
    (hbudget : 32 + (K : ℝ) ≤ lam * (B : ℝ)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ c m overhead : ℝ,
        0 < m → m ≤ c → m ≤ 1 - c →
        (B : ℝ) * (Nat.log2 n : ℝ) ≤ m * n →
        overhead ≤ (K : ℝ) * (Nat.log2 n : ℝ) * (2 : ℝ) ^ n / n →
        ∃ h k w F b : ℕ,
          n / 2 + 1 ≤ h ∧ h ≤ n ∧ k = 2 ^ h ∧
          h = (⌊lam * m * (2 : ℝ)^n / n⌋₊).log2 ∧
          w = ⌊(1 - 3*lam)*m*(2:ℝ)^n/k⌋₊ ∧ F = ⌊(c-m)*(2:ℝ)^n⌋₊ ∧
          lam * m * (2 : ℝ) ^ n / (2 * n) ≤ (k : ℝ) ∧
          (k : ℝ) ≤ lam * m * (2 : ℝ) ^ n / n ∧
          n + 2 ≤ b ∧ 7 ≤ b ∧
          b = Nat.floor ((c + lam * m) * (2 : ℝ) ^ n / n) ∧
          b * n ≤ 2 ^ n ∧
          usedBits k w F + transmittedBits k w ≤ (2 : ℝ) ^ n ∧
          m * (2 : ℝ) ^ n / 2 ≤ transmittedBits k w ∧
          usedBits k w F ≤ (c - 3 * lam * m) * (2 : ℝ) ^ n ∧
          (n : ℝ) / (2 * lam) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ 2 * n / lam ∧
          usedBits k w F + (k : ℝ) * n + overhead ≤ c * (2 : ℝ) ^ n ∧
          (n + 8) * (b : ℝ) ≤ (F : ℝ) + (1 + 8 * lam) * transmittedBits k w := by
  rcases dyadic_choice_explicit B lam hlam (by linarith [hbudget]) with
    ⟨Ndyadic, hdyadic⟩
  rcases SuperlinearMcsp.Growth.polylog_absorbed 1 2 2 (by omega) with
    ⟨Npoly, hpoly⟩
  let n₀ := max 5 (max 2 (max Ndyadic Npoly))
  refine ⟨n₀, ?_⟩
  intro n hn c m overhead hm hmc hm1 hmlog hoverInput
  have hnBase : max 2 (max Ndyadic Npoly) ≤ n :=
    Nat.le_trans (Nat.le_max_right 5 (max 2 (max Ndyadic Npoly))) hn
  have hnDyadic : Ndyadic ≤ n := by
    exact Nat.le_trans (Nat.le_max_left Ndyadic Npoly)
      (Nat.le_trans (Nat.le_max_right 2 (max Ndyadic Npoly)) hnBase)
  obtain ⟨h, k, hh, hkEq, hlogEq, hklo, hkhi⟩ := hdyadic n hnDyadic m hm hmlog
  let N : ℝ := (2 : ℝ) ^ n
  let wx : ℝ := (1 - 3 * lam) * m * N / (k : ℝ)
  let fx : ℝ := (c - m) * N
  let bx : ℝ := (c + lam * m) * N / n
  let w : ℕ := Nat.floor wx
  let F : ℕ := Nat.floor fx
  let b : ℕ := Nat.floor bx
  have hn₂ : 2 ≤ n := by
    have := Nat.le_trans (Nat.le_max_left 2 (max Ndyadic Npoly)) hnBase
    omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hlog : 1 ≤ Nat.log2 n := log2_pos_of_two_le n hn₂
  have hlogR : (1 : ℝ) ≤ (Nat.log2 n : ℝ) := by exact_mod_cast hlog
  have hmnB : (B : ℝ) ≤ m * n := by
    have hB : (B : ℝ) ≤ (B : ℝ) * (Nat.log2 n : ℝ) := by nlinarith [hlogR]
    exact le_trans hB hmlog
  have hmpos : 0 ≤ m := le_of_lt hm
  have hmle1 : m ≤ 1 := by linarith [hm1, hmc, hm]
  have hc0 : 0 ≤ c := le_trans (le_of_lt hm) hmc
  have hc1 : c ≤ 1 := by linarith [hm1, hm]
  have hcoeffW : 0 < 1 - 3 * lam := by nlinarith [hlammax]
  have hkposR : 0 < (k : ℝ) := by
    have hpos : 0 < lam * m * N / (2 * n) := by positivity
    linarith [hklo]
  have hwxpos : 0 ≤ wx := by
    dsimp [wx]
    positivity
  have hfxpos : 0 ≤ fx := by
    dsimp [fx]
    positivity
  have hbxpos : 0 ≤ bx := by
    dsimp [bx]
    have hlamM : 0 ≤ lam * m := mul_nonneg (le_of_lt hlam) hmpos
    have hcoeff : 0 ≤ c + lam * m := by linarith [hc0, hlamM]
    exact div_nonneg (mul_nonneg hcoeff (le_of_lt hNpos)) (le_of_lt hnR)
  have hwfloor := nat_floor_sandwich wx hwxpos
  have hffloor := nat_floor_sandwich fx hfxpos
  have hbfloor := nat_floor_sandwich bx hbxpos
  have hwlo : wx - 1 ≤ (w : ℝ) := by simpa [w] using hwfloor.1
  have hwhi : (w : ℝ) ≤ wx := by simpa [w] using hwfloor.2
  have hflo : fx - 1 ≤ (F : ℝ) := by simpa [F] using hffloor.1
  have hfhi : (F : ℝ) ≤ fx := by simpa [F] using hffloor.2
  have hbhi : (b : ℝ) ≤ bx := by simpa [b] using hbfloor.2
  have hKle : (K : ℝ) ≤ lam * (B : ℝ) := by linarith [hbudget]
  have hKlog : (K : ℝ) * (Nat.log2 n : ℝ) ≤ lam * m * n := by
    calc
      (K : ℝ) * (Nat.log2 n : ℝ) ≤
          lam * (B : ℝ) * (Nat.log2 n : ℝ) :=
        mul_le_mul_of_nonneg_right hKle (le_of_lt (by exact_mod_cast (show 0 < Nat.log2 n by omega)))
      _ ≤ lam * m * n := by
        have hmul := mul_le_mul_of_nonneg_left hmlog (le_of_lt hlam)
        nlinarith [hmul]
  have hover : overhead ≤ lam * m * N := by
    calc
      overhead ≤ (K : ℝ) * (Nat.log2 n : ℝ) * N / n := hoverInput
      _ = ((K : ℝ) * (Nat.log2 n : ℝ)) * (N / n) := by ring
      _ ≤ (lam * m * n) * (N / n) :=
        mul_le_mul_of_nonneg_right hKlog (by positivity)
      _ = lam * m * N := by field_simp [ne_of_gt hnR]
  have hbn : (b : ℝ) * n ≤ (c + lam * m) * N := by
    have hb' : (b : ℝ) ≤ (c + lam * m) * N / n := by simpa [bx] using hbhi
    exact (le_div_iff₀ hnR).1 (by simpa [mul_comm] using hb')
  have hBpos : 1 ≤ (B : ℝ) := by
    have hlamB : 32 ≤ lam * (B : ℝ) := by linarith [hbudget]
    nlinarith [hlammax]
  have hcoeffCap : c + lam * m ≤ 1 := by
    have hlamle1 : lam ≤ 1 := by linarith [hlammax]
    have hmul := mul_le_mul_of_nonneg_left hm1 (le_of_lt hlam)
    nlinarith [hmul, hlamle1, hc1]
  have hcapR : (b : ℝ) * n ≤ N := by
    nlinarith [hbn, hcoeffCap, hNpos]
  have hcapR' : ((b * n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    simpa [N, Nat.cast_mul, Nat.cast_pow] using hcapR
  have hcap : b * n ≤ 2 ^ n := by exact_mod_cast hcapR'
  have hqle : n / 2 ≤ n - n / 2 := by omega
  have hnpoly := hpoly n
    (Nat.le_trans (Nat.le_max_right Ndyadic Npoly)
      (Nat.le_trans (Nat.le_max_right 2 (max Ndyadic Npoly)) hnBase))
  have hnSq : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 2) := by
    have hnpoly' : (n + 1) ^ 2 ≤ 2 ^ (n / 2) := by simpa using hnpoly
    have hnpolyR : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 2) := by
      exact_mod_cast hnpoly'
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    rw [hcast] at hnpolyR
    nlinarith [hnpolyR]
  have hpowid : (2 : ℝ) ^ n =
      (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n - n / 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hpowdiv : (2 : ℝ) ^ (n - n / 2) ≤ N / (n : ℝ) ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).2
    calc
      (2 : ℝ) ^ (n - n / 2) * (n : ℝ) ^ 2 =
          (n : ℝ) ^ 2 * (2 : ℝ) ^ (n - n / 2) := by ring
      _ ≤ (2 : ℝ) ^ (n / 2) * (2 : ℝ) ^ (n - n / 2) := by
        exact mul_le_mul_of_nonneg_right hnSq
          (le_of_lt (by positivity : 0 < (2 : ℝ) ^ (n - n / 2)))
      _ = (2 : ℝ) ^ n := hpowid.symm
      _ = N := by rfl
  have hNdivSq : (2 : ℝ) ^ (n / 2) ≤ N / (n : ℝ) ^ 2 := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hqle
    exact le_trans hpow hpowdiv
  have hbxLower : (n : ℝ) + 3 ≤ bx := by
    have hmn : (B : ℝ) / n ≤ m := (div_le_iff₀ hnR).2 (by simpa [mul_comm] using hmnB)
    have hcoeff : (B : ℝ) / n ≤ c + lam * m := by
      have hlamM : 0 ≤ lam * m := mul_nonneg (le_of_lt hlam) hmpos
      linarith [hmn, hmc, hlamM]
    have hx : (n : ℝ) + 3 ≤ (n : ℝ) ^ 2 := by nlinarith [hn₂]
    have hsmall : (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n / 2) := hnSq
    have hlarge : (n : ℝ) + 3 ≤ N / (n : ℝ) ^ 2 :=
      le_trans (le_trans hx hsmall) hNdivSq
    have hscaled : N / (n : ℝ) ^ 2 ≤ bx := by
      dsimp [bx]
      have hmul := mul_le_mul_of_nonneg_right hcoeff
        (le_of_lt (by positivity : 0 < N / n))
      field_simp [ne_of_gt hnR]
      nlinarith [hmul, hBpos]
    exact le_trans hlarge hscaled
  have hbLowerR : (n : ℝ) + 2 ≤ (b : ℝ) := by
    have hfloor := hbfloor.1
    dsimp [bx] at hbxLower
    linarith [hfloor, hbxLower]
  have hbLower : n + 2 ≤ b := by exact_mod_cast hbLowerR
  have hbSeven : 7 ≤ b := by omega
  have hNdiv : 1 ≤ N / n := by
    have hnPow : n ≤ 2 ^ n := by
      have h := succ_le_pow_two n
      omega
    have hnPowR : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hnPow
    change (1 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ)
    exact (le_div_iff₀ hnR).2 (by simpa using hnPowR)
  have hlammn : 32 ≤ lam * m * n := by
    have hlamB : 32 ≤ lam * (B : ℝ) := by linarith [hbudget]
    have hmul := mul_le_mul_of_nonneg_left hmnB (le_of_lt hlam)
    nlinarith [hmul, hlamB]
  have hlamMle : lam * m ≤ 1 / 32 := by
    calc
      lam * m ≤ (1 / 32) * m := mul_le_mul_of_nonneg_right hlammax hmpos
      _ ≤ 1 / 32 := by nlinarith [hmle1]
  have hcoeffb : c + lam * m ≤ 2 := by nlinarith [hc1, hlamMle]
  have hbBound : (b : ℝ) ≤ 2 * (N / n) := by
    calc
      (b : ℝ) ≤ (c + lam * m) * N / n := by simpa [bx] using hbhi
      _ = (c + lam * m) * (N / n) := by ring
      _ ≤ 2 * (N / n) := mul_le_mul_of_nonneg_right hcoeffb (by positivity)
  have hkBound : (k : ℝ) ≤ (lam * m) * (N / n) := by
    calc
      (k : ℝ) ≤ lam * m * N / n := hkhi
      _ = (lam * m) * (N / n) := by ring
  have h8b : 8 * (b : ℝ) + (k : ℝ) + 1 ≤ 2 * lam * m * N := by
    have hb8 : 8 * (b : ℝ) ≤ 16 * (N / n) := by linarith [hbBound]
    have hkn : (k : ℝ) ≤ (1 / 32) * (N / n) := by
      calc
        (k : ℝ) ≤ lam * m * (N / n) := hkBound
        _ ≤ (1 / 32) * (N / n) :=
          mul_le_mul_of_nonneg_right hlamMle (le_of_lt (by positivity))
    have hleft : 8 * (b : ℝ) + (k : ℝ) + 1 ≤ 18 * (N / n) := by
      have h1 : (1 : ℝ) ≤ N / n := hNdiv
      calc
        8 * (b : ℝ) + (k : ℝ) + 1 ≤ 16 * (N / n) + (1 / 32) * (N / n) + 1 :=
          by linarith [hb8, hkn]
        _ ≤ 18 * (N / n) := by nlinarith [h1]
    have hright : 18 * (N / n) ≤ 2 * lam * m * N := by
      have h64 : 64 ≤ 2 * lam * m * n := by nlinarith [hlammn]
      calc
        18 * (N / n) ≤ 64 * (N / n) := by nlinarith [hNdiv]
        _ ≤ (2 * lam * m * n) * (N / n) :=
          mul_le_mul_of_nonneg_right h64 (by positivity)
        _ = 2 * lam * m * N := by field_simp [ne_of_gt hnR]
    exact le_trans hleft hright
  have hNdivUpper : N / n ≤ N := by
    apply (div_le_iff₀ hnR).2
    have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [hNpos, hnR1]
  have hkUpperN : (k : ℝ) ≤ N := by
    calc
      (k : ℝ) ≤ lam * m * N / n := hkhi
      _ = lam * m * (N / n) := by ring
      _ ≤ (1 / 32) * (N / n) :=
        mul_le_mul_of_nonneg_right hlamMle (by positivity)
      _ ≤ (1 / 32) * N := mul_le_mul_of_nonneg_left hNdivUpper (by positivity)
      _ ≤ N := by
        simpa using mul_le_mul_of_nonneg_right
          (by norm_num : (1 / 32 : ℝ) ≤ 1) (le_of_lt hNpos)
  have hkUpperR' : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    simpa [N, Nat.cast_pow] using hkUpperN
  have hkNatUpper : k ≤ 2 ^ n := by exact_mod_cast hkUpperR'
  have hhUpper : h ≤ n := by
    by_contra hbad
    have hpow : 2 ^ n < 2 ^ h := Nat.pow_lt_pow_right (by omega) (by omega)
    have hkeq : 2 ^ h ≤ 2 ^ n := by simpa [hkEq] using hkNatUpper
    omega
  have hnOne : 1 ≤ n := by omega
  have heps : 16 * lam ≤ 16 * lam := le_rfl
  have hRestr := restriction_bookkeeping n N c m lam (16 * lam) k w F b overhead
    (by rfl) hnOne hm hmc hm1 hlam hlammax heps
    hklo hkhi (by simpa [wx] using hwlo) (by simpa [wx] using hwhi)
    (by simpa [fx] using hflo) (by simpa [fx] using hfhi) hover hbn h8b
  refine ⟨h, k, w, F, b, hh, hhUpper, hkEq, hlogEq, rfl, rfl, hklo, hkhi,
    hbLower, hbSeven, ?_, hcap, ?_⟩
  · rfl
  have hcoef : 1 + 16 * lam / 2 = 1 + 8 * lam := by ring
  rw [hcoef] at hRestr
  simpa [N] using hRestr

/-- Eventually the actual floor parameters satisfy all premises of the finite
restriction bookkeeping lemma. The growth assumption uses `Nat.log2 n`. -/
theorem actual_boundary_data_eventually (K B : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hlammax : lam ≤ 1 / 32)
    (hbudget : 32 + (K : ℝ) ≤ lam * (B : ℝ)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ c m overhead : ℝ,
        0 < m → m ≤ c → m ≤ 1 - c →
        (B : ℝ) * (Nat.log2 n : ℝ) ≤ m * n →
        overhead ≤ (K : ℝ) * (Nat.log2 n : ℝ) * (2 : ℝ) ^ n / n →
        ∃ h k w F b : ℕ,
          n / 2 + 1 ≤ h ∧ h ≤ n ∧ k = 2 ^ h ∧
          lam * m * (2 : ℝ) ^ n / (2 * n) ≤ (k : ℝ) ∧
          (k : ℝ) ≤ lam * m * (2 : ℝ) ^ n / n ∧
          n + 2 ≤ b ∧ 7 ≤ b ∧
          b = Nat.floor ((c + lam * m) * (2 : ℝ) ^ n / n) ∧
          b * n ≤ 2 ^ n ∧
          usedBits k w F + transmittedBits k w ≤ (2 : ℝ) ^ n ∧
          m * (2 : ℝ) ^ n / 2 ≤ transmittedBits k w ∧
          usedBits k w F ≤ (c - 3 * lam * m) * (2 : ℝ) ^ n ∧
          (n : ℝ) / (2 * lam) ≤ (w : ℝ) ∧
          (w : ℝ) ≤ 2 * n / lam ∧
          usedBits k w F + (k : ℝ) * n + overhead ≤ c * (2 : ℝ) ^ n ∧
          (n + 8) * (b : ℝ) ≤ (F : ℝ) + (1 + 8 * lam) * transmittedBits k w := by
  obtain ⟨N,hN⟩ := actual_boundary_shape_eventually K B lam hlam hlammax hbudget
  refine ⟨N,?_⟩
  intro n hn c m overhead hm hmc hm₁ hmlog hcost
  obtain ⟨h,k,w,F,b,hl,hu,hk,_,_,_,hr⟩ := hN n hn c m overhead hm hmc hm₁ hmlog hcost
  exact ⟨h,k,w,F,b,hl,hu,hk,hr⟩

set_option maxHeartbeats 50000
/-- A dyadic envelope for `n^(1/d)`; it differs from that real power by a
constant factor depending only on d. -/
def dyadicScale (d n : ℕ) : ℕ := 2 ^ (Nat.log2 n / d)

/-- Halving the argument loses at most a factor two in the dyadic envelope. -/
theorem dyadicScale_half (d n h : ℕ) (hd : 0 < d) (hn : 2 ≤ n)
    (hh : n / 2 ≤ h) : dyadicScale d n ≤ 2 * dyadicScale d h := by
  have hhpos : 0 < h := by omega
  let a := Nat.log2 h
  have hlog := (Nat.log2_eq_iff (Nat.ne_of_gt hhpos)).1 (by rfl : Nat.log2 h = a)
  have hnle : n ≤ 2 * h + 1 := by omega
  have htwopow : 2 * 2 ^ (a + 1) = 2 ^ (a + 2) := by ring
  have hpowUpper : n < 2 ^ (a + 2) := by
    have hstep : 2 * h + 1 < 2 * 2 ^ (a + 1) := by omega
    rw [← htwopow]
    exact lt_of_le_of_lt hnle hstep
  have hlogn : Nat.log2 n ≤ a + 1 := by
    by_contra hbad
    have hlarge : a + 2 ≤ Nat.log2 n := by omega
    have hn0 : n ≠ 0 := by omega
    have hpowLower : 2 ^ (a + 2) ≤ n := (Nat.le_log2 hn0).1 hlarge
    omega
  have hdivsucc : (a + 1) / d ≤ a / d + 1 := div_succ_le a d hd
  have hdivmono : Nat.log2 n / d ≤ (a + 1) / d := Nat.div_le_div_right hlogn
  have hquot : Nat.log2 n / d ≤ a / d + 1 := le_trans hdivmono hdivsucc
  have hpow : 2 ^ (Nat.log2 n / d) ≤ 2 ^ (a / d + 1) :=
    Nat.pow_le_pow_right (by omega) hquot
  calc
    dyadicScale d n = 2 ^ (Nat.log2 n / d) := rfl
    _ ≤ 2 ^ (a / d + 1) := hpow
    _ = 2 * dyadicScale d h := by simp [dyadicScale, a, Nat.pow_succ, Nat.mul_comm]

/-- Every fixed target is eventually reached by the dyadic polynomial envelope. -/
theorem dyadicScale_eventually_ge (d target : ℕ) (hd : 0 < d) :
    ∃ H₀ : ℕ, ∀ h : ℕ, H₀ ≤ h → target ≤ dyadicScale d h := by
  let H₀ := 2 ^ (d * (Nat.log2 target + 1))
  refine ⟨H₀, ?_⟩
  intro h hh
  by_cases htarget : target = 0
  · simp [dyadicScale, htarget]
  have hpos : h ≠ 0 := by
    have hpow : 0 < H₀ := by simp [H₀]
    omega
  have hexp : d * (Nat.log2 target + 1) ≤ Nat.log2 h := by
    apply (Nat.le_log2 hpos).2
    simpa [H₀] using hh
  have hdiv : Nat.log2 target + 1 ≤ Nat.log2 h / d := by
    apply (Nat.le_div_iff_mul_le hd).2
    simpa [Nat.mul_comm] using hexp
  have htargetlt : target < 2 ^ (Nat.log2 target + 1) :=
    (Nat.log2_eq_iff htarget).1 (by rfl : Nat.log2 target = Nat.log2 target) |>.2
  have hpow : 2 ^ (Nat.log2 target + 1) ≤ 2 ^ (Nat.log2 h / d) :=
    Nat.pow_le_pow_right (by omega) hdiv
  exact le_trans (Nat.le_of_lt htargetlt) (by simpa [dyadicScale] using hpow)

/-- The `D·kw` term is absorbed once the dyadic envelope is large enough. -/
theorem absorb_kw_correction (D delta n h k w qH : ℕ) (lam : ℝ)
    (hlam : 0 < lam) (hh : n / 2 + 1 ≤ h)
    (hwidth : (w : ℝ) ≤ 2 * n / lam)
    (hqLarge : 8 * (D : ℝ) ≤ lam * delta * qH) :
    2 * D * k * w ≤ delta * k * h * qH := by
  have hnle : (n : ℝ) ≤ 2 * h := by
    have hnleNat : n ≤ 2 * h := by omega
    exact_mod_cast hnleNat
  have hwscaled : lam * w ≤ 4 * h := by
    calc
      lam * (w : ℝ) ≤ lam * (2 * n / lam) :=
        mul_le_mul_of_nonneg_left hwidth (le_of_lt hlam)
      _ = 2 * n := by field_simp [ne_of_gt hlam]
      _ ≤ 4 * h := by nlinarith [hnle]
  have hleft : 2 * (D : ℝ) * k * (w : ℝ) * lam ≤ 8 * (D : ℝ) * h * k := by
    have hmul := mul_le_mul_of_nonneg_right hwscaled
      (by positivity : 0 ≤ 2 * (D : ℝ) * k)
    nlinarith [hmul]
  have hright : 8 * (D : ℝ) * h * k ≤ lam * delta * qH * h * k := by
    have hmul := mul_le_mul_of_nonneg_right hqLarge
      (by positivity : 0 ≤ (h : ℝ) * k)
    nlinarith [hmul]
  have hmul :
      (2 * (D : ℝ) * k * w) * lam ≤ (delta * k * h * qH) * lam := by
    calc
      (2 * (D : ℝ) * k * w) * lam ≤ 8 * (D : ℝ) * h * k := hleft
      _ ≤ lam * delta * qH * h * k := hright
      _ = (delta * k * h * qH) * lam := by ring
  have hreal : 2 * (D : ℝ) * k * w ≤ delta * k * h * qH :=
    le_of_mul_le_mul_right hmul hlam
  exact_mod_cast hreal

/-- A fixed `O(kw)` correction is eventually absorbed uniformly whenever
`h≥n/2`; the target dyadic scale may be chosen once from the constants. -/
theorem absorb_kw_eventually (d D delta : ℕ) (lam : ℝ)
    (hd : 0 < d) (hlam : 0 < lam)
    (target : ℕ) (hTarget : 8 * (D : ℝ) ≤ lam * delta * target) :
    ∃ n₀ : ℕ, ∀ n h k w : ℕ, n₀ ≤ n → n / 2 + 1 ≤ h →
      (w : ℝ) ≤ 2 * n / lam →
      2 * D * k * w ≤ delta * k * h * dyadicScale d h := by
  obtain ⟨H₀, hscale⟩ := dyadicScale_eventually_ge d target hd
  refine ⟨2 * H₀, ?_⟩
  intro n h k w hn hh hwidth
  have hH : H₀ ≤ n / 2 := by omega
  have hhWeak : n / 2 ≤ h := by omega
  have htarget : target ≤ dyadicScale d h :=
    hscale h (le_trans hH hhWeak)
  have htargetR : (target : ℝ) ≤ (dyadicScale d h : ℝ) := by exact_mod_cast htarget
  have htargetScale : lam * delta * target ≤ lam * delta * dyadicScale d h :=
    mul_le_mul_of_nonneg_left htargetR
      (mul_nonneg (le_of_lt hlam) (by positivity : 0 ≤ (delta : ℝ)))
  have hlarge : 8 * (D : ℝ) ≤ lam * delta * dyadicScale d h :=
    le_trans hTarget htargetScale
  exact absorb_kw_correction D delta n h k w (dyadicScale d h) lam hlam hh hwidth
    hlarge

set_option maxHeartbeats 200000
/-- If the sparse-relation lower bound dominates the `O(kw)` correction, the
outer circuit has a fixed-fraction lower bound at the dyadic scale. -/
theorem relation_outer_transfer
    (delta D n h k w qH qN S G : ℕ) (lam m N : ℝ)
    (hlam : 0 < lam) (hm : 0 ≤ m) (hN : 0 ≤ N)
    (hn : 2 ≤ n) (hh : n / 2 + 1 ≤ h)
    (hklo : lam * m * N / (2 * n) ≤ (k : ℝ))
    (hq : qN ≤ 2 * qH)
    (hrel : delta * k * h * qH ≤ S + k * w)
    (hcompare : S + k * w ≤ G + D * k * w)
    (habsorb : 2 * D * k * w ≤ delta * k * h * qH) :
    (delta : ℝ) * lam / 16 * m * N * qN ≤ G := by
  have hrel' : (delta : ℝ) * k * h * qH ≤ S + k * w := by exact_mod_cast hrel
  have hcompare' : (S : ℝ) + k * w ≤ G + D * k * w := by exact_mod_cast hcompare
  have habsorb' : 2 * D * k * w ≤ (delta : ℝ) * k * h * qH := by
    exact_mod_cast habsorb
  have hbase : (delta : ℝ) * k * h * qH ≤ 2 * G := by linarith [hrel', hcompare', habsorb']
  have hq' : (qN : ℝ) ≤ 2 * qH := by exact_mod_cast hq
  have hqscaled :
      (delta : ℝ) * k * h * qN ≤ 2 * ((delta : ℝ) * k * h * qH) := by
    calc
      (delta : ℝ) * k * h * qN = ((delta : ℝ) * k * h) * (qN : ℝ) := by ring
      _ ≤ ((delta : ℝ) * k * h) * (2 * qH) :=
        mul_le_mul_of_nonneg_left hq' (by positivity)
      _ = 2 * ((delta : ℝ) * k * h * qH) := by ring
  have hcore : (delta : ℝ) * k * h * qN ≤ 4 * G := by linarith [hqscaled, hbase]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnle : n ≤ 2 * h := by omega
  have hhR : (n : ℝ) / 2 ≤ (h : ℝ) := by
    have hhNat : (n : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hnle
    linarith
  have hposh : 0 < (h : ℝ) := by linarith [hhR]
  have hfrac : (1 : ℝ) / 2 ≤ (h : ℝ) / n := by
    apply (le_div_iff₀ hnR).2
    nlinarith [hhR]
  have hscale : lam * m * N / 4 ≤ (lam * m * N / (2 * n)) * h := by
    have hnonneg : 0 ≤ lam * m * N / 2 := by positivity
    calc
      lam * m * N / 4 = (lam * m * N / 2) * (1 / 2) := by ring
      _ ≤ (lam * m * N / 2) * (h / n) := mul_le_mul_of_nonneg_left hfrac hnonneg
      _ = (lam * m * N / (2 * n)) * h := by field_simp [ne_of_gt hnR]
  have hkh : lam * m * N / 4 ≤ (k : ℝ) * h :=
    le_trans hscale (mul_le_mul_of_nonneg_right hklo (le_of_lt hposh))
  have hmult :
      (delta : ℝ) * lam / 4 * m * N * qN ≤ (delta : ℝ) * k * h * qN := by
    calc
      (delta : ℝ) * lam / 4 * m * N * qN =
          ((delta : ℝ) * qN) * (lam * m * N / 4) := by ring
      _ ≤ ((delta : ℝ) * qN) * ((k : ℝ) * h) :=
        mul_le_mul_of_nonneg_left hkh (by positivity)
      _ = (delta : ℝ) * k * h * qN := by ring
  have hfracCore : (delta : ℝ) * lam / 4 * m * N * qN ≤ 4 * G :=
    le_trans hmult hcore
  have hcoef :
      (delta : ℝ) * lam / 4 * m * N * qN =
        4 * ((delta : ℝ) * lam / 16 * m * N * qN) := by ring
  rw [hcoef] at hfracCore
  nlinarith [hfracCore]

/-- Combined eventual form: a relation lower bound of order `k*h*q(h)` and an
`O(kw)` comparison imply an outer lower bound of order `m*N*q(n)`. -/
theorem dyadic_relation_outer_eventually
    (d delta D target : ℕ) (lam : ℝ)
    (hd : 0 < d) (hlam : 0 < lam)
    (hTarget : 8 * (D : ℝ) ≤ lam * delta * target) :
    ∃ n₀ : ℕ, ∀ n h k w S G : ℕ, ∀ m N : ℝ,
      n₀ ≤ n → n / 2 + 1 ≤ h →
      0 ≤ m → 0 ≤ N →
      lam * m * N / (2 * n) ≤ (k : ℝ) →
      (w : ℝ) ≤ 2 * n / lam →
      delta * k * h * dyadicScale d h ≤ S + k * w →
      S + k * w ≤ G + D * k * w →
      (delta : ℝ) * lam / 16 * m * N * dyadicScale d n ≤ G := by
  obtain ⟨n₀, habsorb⟩ := absorb_kw_eventually d D delta lam hd hlam target hTarget
  let threshold := max 2 n₀
  refine ⟨threshold, ?_⟩
  intro n h k w S G m N hn hh hm hN hklo hwidth hrel hcompare
  have hnAbsorb : n₀ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hn2 : 2 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hAbs := habsorb n h k w hnAbsorb hh hwidth
  have hhWeak : n / 2 ≤ h := by omega
  have hq := dyadicScale_half d n h hd hn2 hhWeak
  exact relation_outer_transfer delta D n h k w (dyadicScale d h) (dyadicScale d n)
    S G lam m N hlam hm hN hn2 hh hklo hq hrel hcompare hAbs

end SuperlinearMcsp.BoundaryScale
