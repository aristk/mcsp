/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.TimeScale
import SuperlinearMcsp.Growth

namespace SuperlinearMcsp.Budget

private theorem succ_le_pow_two (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hsmall : n + 2 ≤ 2 * (n + 1) := by omega
      calc
        n + 2 ≤ 2 * (n + 1) := hsmall
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

/-- The §9.1–§9.5 size assumptions imply the time-scale bound, with any fixed
polynomial factor and timeout multiplier absorbed into the eventual threshold. -/
theorem budget_time_bound_eventually (C c k multiplier A : Nat) (hA : 101 ≤ A) :
    ∃ N : Nat, ∀ n H Q m0 P W g z x logQ : Nat,
      N ≤ n →
      2 ^ n ≤ H → H < 2 ^ (n + 1) →
      2 ^ (n / 2) ≤ W →
      P * W = m0 * Q →
      m0 ≤ 2 ^ H * H * 2 ^ (n / (4 * A) + 1) →
      g * 2 ^ (3 * n / 4) ≤ P →
      z * 2 ^ (n / A) ≤ C * P * (W + 1) →
      x ≤ Q * (2 ^ H / H + logQ) →
      logQ ≤ c * (n + 1) →
      multiplier * (n + 1) ^ k *
          (H * (g * 2 ^ (n / 16 + 1)) + z + H * x) ≤ H * (Q * 2 ^ H) := by
  have hApos : 0 < A := by omega
  let timeCoeff : Nat := multiplier * (2 * C + 2)
  rcases SuperlinearMcsp.TimeScale.time_scale_eventually timeCoeff k A hA
      with ⟨Ntime, htime⟩
  rcases SuperlinearMcsp.Growth.polylog_absorbed c 2 1 (by omega)
      with ⟨Nlog, hlog⟩
  let N := max Ntime Nlog
  refine ⟨N, ?_⟩
  intro n H Q m0 P W g z x logQ hn hHlo hHhi hW hPW hm0 hgJ hz hx hlogQ
  have hnTime : Ntime ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hnLog : Nlog ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hnH : n ≤ H := by
    calc
      n ≤ n + 1 := Nat.le_succ n
      _ ≤ 2 ^ n := succ_le_pow_two n
      _ ≤ H := hHlo
  let L : Nat := 2 ^ H
  let base : Nat := Q * L
  let U : Nat := 2 ^ (n / 16 + 1)
  let J : Nat := 2 ^ (3 * n / 4)
  let W0 : Nat := 2 ^ (n / 2)
  let e : Nat := n / (4 * A) + 1
  have hHlarge : Nlog ≤ H := Nat.le_trans hnLog hnH
  have hHpoly : c * (H + 1) ^ 2 ≤ L := by
    simpa [L, Nat.div_one] using hlog H hHlarge
  have hHlog : H * logQ ≤ L := by
    calc
      H * logQ ≤ H * (c * (n + 1)) := Nat.mul_le_mul_left H hlogQ
      _ = (c * H) * (n + 1) := by ac_rfl
      _ ≤ (c * (H + 1)) * (H + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left c (Nat.le_succ H))
          (Nat.add_le_add_right hnH 1)
      _ = c * (H + 1) ^ 2 := by simp [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ L := hHpoly
  have hdivL : H * (L / H) ≤ L := by
    simpa [L, Nat.mul_comm] using Nat.mul_div_le (2 ^ H) H
  have hxH : x * H ≤ 2 * base := by
    calc
      x * H ≤ (Q * (L / H + logQ)) * H := Nat.mul_le_mul_right H hx
      _ = Q * (H * (L / H) + H * logQ) := by
        calc
          (Q * (L / H + logQ)) * H = (Q * (L / H) + Q * logQ) * H := by
            rw [Nat.mul_add]
          _ = Q * (L / H) * H + Q * logQ * H := by rw [Nat.add_mul]
          _ = Q * (H * (L / H)) + Q * (H * logQ) := by ac_rfl
          _ = Q * (H * (L / H) + H * logQ) := by rw [Nat.mul_add]
      _ ≤ Q * (L + L) := Nat.mul_le_mul_left Q (Nat.add_le_add hdivL hHlog)
      _ = Q * L + Q * L := by rw [Nat.mul_add]
      _ = 2 * base := by rw [← Nat.two_mul]
  have hWpos : 1 ≤ W := by
    calc
      1 ≤ W0 := by have hp := succ_le_pow_two (n / 2); dsimp [W0]; omega
      _ ≤ W := hW
  have hWplus : W + 1 ≤ 2 * W := by omega
  have hgroupBase : g * W0 * J ≤ base * H * 2 ^ e := by
    calc
      g * W0 * J ≤ g * W * J := Nat.mul_le_mul_right J (Nat.mul_le_mul_left g hW)
      _ = (g * J) * W := by ac_rfl
      _ ≤ P * W := Nat.mul_le_mul_right W hgJ
      _ = m0 * Q := hPW
      _ ≤ (L * H * 2 ^ e) * Q := Nat.mul_le_mul_right Q hm0
      _ = base * H * 2 ^ e := by dsimp [base]; ac_rfl
  have hCoeff : multiplier ≤ timeCoeff := by
    dsimp [timeCoeff]
    calc
      multiplier = multiplier * 1 := by simp
      _ ≤ multiplier * (2 * C + 2) := Nat.mul_le_mul_left multiplier (by omega)
  have hSharedCoeff : multiplier * (2 * C) ≤ timeCoeff := by
    dsimp [timeCoeff]
    exact Nat.mul_le_mul_left multiplier (by omega)
  have hTwoCoeff : multiplier * 2 ≤ timeCoeff := by
    dsimp [timeCoeff]
    exact Nat.mul_le_mul_left multiplier (by omega)
  have hgroupScaled :
      (multiplier * g) * W0 * J ≤ timeCoeff * base * H * 2 ^ e := by
    calc
      (multiplier * g) * W0 * J = multiplier * (g * W0 * J) := by ac_rfl
      _ ≤ multiplier * (base * H * 2 ^ e) := Nat.mul_le_mul_left multiplier hgroupBase
      _ ≤ timeCoeff * (base * H * 2 ^ e) := Nat.mul_le_mul_right _ hCoeff
      _ = timeCoeff * base * H * 2 ^ e := by ac_rfl
  have hsharedBase : z * 2 ^ (n / A) ≤ (2 * C) * (base * H * 2 ^ e) := by
    calc
      z * 2 ^ (n / A) ≤ C * P * (W + 1) := hz
      _ ≤ C * P * (2 * W) := Nat.mul_le_mul_left (C * P) hWplus
      _ = (2 * C) * (P * W) := by ac_rfl
      _ = (2 * C) * (m0 * Q) := by rw [hPW]
      _ ≤ (2 * C) * ((L * H * 2 ^ e) * Q) :=
        Nat.mul_le_mul_left (2 * C) (Nat.mul_le_mul_right Q hm0)
      _ = (2 * C) * (base * H * 2 ^ e) := by dsimp [base]; ac_rfl
  have hsharedScaled :
      (multiplier * z) * 2 ^ (n / A) ≤ timeCoeff * base * H * 2 ^ e := by
    calc
      (multiplier * z) * 2 ^ (n / A) = multiplier * (z * 2 ^ (n / A)) := by ac_rfl
      _ ≤ multiplier * ((2 * C) * (base * H * 2 ^ e)) :=
        Nat.mul_le_mul_left multiplier hsharedBase
      _ = (multiplier * (2 * C)) * (base * H * 2 ^ e) := by ac_rfl
      _ ≤ timeCoeff * (base * H * 2 ^ e) := Nat.mul_le_mul_right _ hSharedCoeff
      _ = timeCoeff * base * H * 2 ^ e := by ac_rfl
  have hthirdScaled : (multiplier * x) * H ≤ timeCoeff * base := by
    calc
      (multiplier * x) * H = multiplier * (x * H) := by ac_rfl
      _ ≤ multiplier * (2 * base) := Nat.mul_le_mul_left multiplier hxH
      _ = (multiplier * 2) * base := by ac_rfl
      _ ≤ timeCoeff * base := Nat.mul_le_mul_right base hTwoCoeff
  have htime := htime n H base (multiplier * g) (multiplier * z) (multiplier * x)
    hnTime hHlo hHhi hgroupScaled hsharedScaled hthirdScaled
  have hscaledSum :
      H * ((multiplier * g) * U) + multiplier * z + H * (multiplier * x) =
        multiplier * (H * (g * U) + z + H * x) := by
    calc
      H * ((multiplier * g) * U) + multiplier * z + H * (multiplier * x) =
          multiplier * (H * (g * U)) + multiplier * z + multiplier * (H * x) := by
            ac_rfl
      _ = multiplier * (H * (g * U) + z + H * x) := by
        simp only [Nat.mul_add]
  have htimeU :
      8 * (n + 1) ^ k *
          (H * ((multiplier * g) * U) + multiplier * z + H * (multiplier * x)) ≤ H * base := by
    simpa [U] using htime
  have hscaledSum' :
      H * ((multiplier * g) * 2 ^ (n / 16 + 1)) + multiplier * z +
          H * (multiplier * x) =
        multiplier * (H * (g * 2 ^ (n / 16 + 1)) + z + H * x) := by
    simpa [U] using hscaledSum
  have htime' :
      8 * (n + 1) ^ k *
          (multiplier * (H * (g * U) + z + H * x)) ≤ H * base := by
    rw [hscaledSum'] at htime
    simpa [U] using htime
  calc
    multiplier * (n + 1) ^ k * (H * (g * U) + z + H * x) =
        multiplier * ((n + 1) ^ k * (H * (g * U) + z + H * x)) := by ac_rfl
    _ ≤ 8 * ((n + 1) ^ k * (multiplier * (H * (g * U) + z + H * x))) := by
      calc
        multiplier * ((n + 1) ^ k * (H * (g * U) + z + H * x)) =
            1 * (multiplier * ((n + 1) ^ k * (H * (g * U) + z + H * x))) := by simp
        _ ≤ 8 * (multiplier * ((n + 1) ^ k * (H * (g * U) + z + H * x))) :=
          Nat.mul_le_mul_right _ (by omega)
        _ = 8 * ((n + 1) ^ k * (multiplier * (H * (g * U) + z + H * x))) := by ac_rfl
    _ = 8 * (n + 1) ^ k * (multiplier * (H * (g * U) + z + H * x)) := by ac_rfl
    _ ≤ H * base := htime'

end SuperlinearMcsp.Budget
