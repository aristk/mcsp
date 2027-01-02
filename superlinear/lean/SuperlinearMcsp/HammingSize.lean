/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.AppBHamming
import SuperlinearMcsp.Claims

/-!
# Size bound for the Hamming approximation family
-/

namespace SuperlinearMcsp.AppB

open Claims (lam)
open scoped Classical

set_option exponentiation.threshold 300
set_option maxRecDepth 4096

theorem hamming_size {n b F T : ℕ} {τ m : ℝ} (hn : 0 < n) (hl : n + 2 ≤ b) (hb : 7 ≤ b)
    (hcap : b * n ≤ 2 ^ n) (ht : 2 ^ 272 ≤ T) (hm : m * (2 : ℝ) ^ n / 2 ≤ T)
    (hc : ((n : ℝ) + 8) * b ≤ F + (1 + 8 * lam) * T) (h₀ : 0 < τ) (h₁ : τ < 1 / 2)
    (he : binEnt τ ≤ lam * m) :
    (approxSmallTables n b ⌊τ * (2 ^ n : ℕ)⌋₊).card ≤ 2 ^ (F + (T + T / 2 ^ 264)) := by
  classical
  let r : ℕ := ⌊τ * (2 ^ n : ℕ)⌋₊
  let small : Finset (Research.B2.Table n) := Tables.smallTables n b
  let tail : ℕ := ∑ j ∈ Finset.range (r + 1), Nat.choose (2 ^ n) j
  have hcount : small.card ≤ 2 ^ (b * n + 8 * b) :=
    Tables.count_le n b hn (by omega) hb hcap
  have htail : (tail : ℝ) ≤ (2 : ℝ) ^ (binEnt τ * (2 ^ n : ℝ)) := by
    simpa [tail, r] using binomial_tail_le_binEnt h₀ h₁ (2 ^ n)
  have happNat : (approxSmallTables n b r).card ≤ small.card * tail := by
    simpa [small, tail] using approxSmallTables_card_le n b r
  have hcountR : (small.card : ℝ) ≤ (2 : ℝ) ^ ((b * n + 8 * b : ℕ) : ℝ) := by
    have hcountR' : (small.card : ℝ) ≤ ((2 ^ (b * n + 8 * b) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast] using hcountR'
  have happR : ((approxSmallTables n b r).card : ℝ) ≤
      (small.card : ℝ) * tail := by
    exact_mod_cast happNat
  have hsizeR : ((approxSmallTables n b r).card : ℝ) ≤
      (2 : ℝ) ^ ((b * n + 8 * b : ℕ) : ℝ) *
        (2 : ℝ) ^ (binEnt τ * (2 ^ n : ℝ)) := by
    exact happR.trans (mul_le_mul hcountR htail (Nat.cast_nonneg _) (by positivity))
  have hcR : ((b * n + 8 * b : ℕ) : ℝ) ≤ F + (1 + 8 * lam) * T := by
    have hc' := hc
    push_cast
    nlinarith [hc']
  have hmN : m * (2 : ℝ) ^ n ≤ 2 * T := by linarith [hm]
  have hentN : binEnt τ * (2 : ℝ) ^ n ≤ 2 * lam * T := by
    calc
      binEnt τ * (2 : ℝ) ^ n ≤ (lam * m) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = lam * (m * (2 : ℝ) ^ n) := by ring
      _ ≤ lam * (2 * T) := mul_le_mul_of_nonneg_left hmN Claims.lam_pos.le
      _ = 2 * lam * T := by ring
  have hexp : ((b * n + 8 * b : ℕ) : ℝ) + binEnt τ * (2 ^ n : ℝ) ≤
      F + (1 + 10 * lam) * T := by
    calc
      _ ≤ (F + (1 + 8 * lam) * T) + 2 * lam * T := add_le_add hcR hentN
      _ = F + (1 + 10 * lam) * T := by ring
  have htailReal : 10 * lam * (T : ℝ) ≤ (T / 2 ^ 264 : ℕ) := by
    let d : ℕ := 2 ^ 264
    have hdpos : 0 < d := by dsimp [d]; positivity
    have hrem : T % d < d := Nat.mod_lt _ hdpos
    have hdivid : T / d * d + T % d = T := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod T d
    have hquot : T < (T / d + 1) * d := by
      calc
        T = T / d * d + T % d := hdivid.symm
        _ < T / d * d + d := Nat.add_lt_add_left hrem _
        _ = (T / d + 1) * d := by ring
    have hlarge : 256 * d ≤ T := by
      dsimp [d]
      calc
        256 * 2 ^ 264 = 2 ^ 8 * 2 ^ 264 := by norm_num
        _ = 2 ^ 272 := by rw [← Nat.pow_add]
        _ ≤ T := ht
    have hnum : 10 * (T : ℝ) ≤ ((T / d : ℕ) : ℝ) * (2 : ℝ) ^ 272 := by
      have hquotR : (T : ℝ) < ((T / d : ℕ) : ℝ) * d + d := by
        have hquotCast : (T : ℝ) < (((T / d + 1) * d : ℕ) : ℝ) := by
          exact_mod_cast hquot
        push_cast at hquotCast
        nlinarith [hquotCast]
      have hlargeR : (256 : ℝ) * d ≤ T := by exact_mod_cast hlarge
      have hdpow : (d : ℝ) * 256 = (2 : ℝ) ^ 272 := by
        norm_num [d]
      rw [← hdpow]
      nlinarith [hquotR, hlargeR]
    calc
      10 * lam * (T : ℝ) = 10 * (T : ℝ) / (2 : ℝ) ^ 272 := by
        rw [lam]
        ring
      _ ≤ ((T / d : ℕ) : ℝ) :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 272)).2 hnum
      _ = (T / 2 ^ 264 : ℕ) := by rfl
  have hexpFinal : ((b * n + 8 * b : ℕ) : ℝ) + binEnt τ * (2 ^ n : ℝ) ≤
      ((F + (T + T / 2 ^ 264) : ℕ) : ℝ) := by
    calc
      _ ≤ F + (1 + 10 * lam) * T := hexp
      _ = F + T + 10 * lam * T := by ring
      _ ≤ F + T + (T / 2 ^ 264 : ℕ) := by nlinarith [htailReal]
      _ = ((F + (T + T / 2 ^ 264) : ℕ) : ℝ) := by push_cast; ring
  have hpow : ((approxSmallTables n b r).card : ℝ) ≤
      (2 : ℝ) ^ ((F + (T + T / 2 ^ 264) : ℕ) : ℝ) := by
    calc
      _ ≤ (2 : ℝ) ^ ((b * n + 8 * b : ℕ) : ℝ) *
          (2 : ℝ) ^ (binEnt τ * (2 ^ n : ℝ)) := hsizeR
      _ = (2 : ℝ) ^ (((b * n + 8 * b : ℕ) : ℝ) + binEnt τ * (2 ^ n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 : ℝ) ^ ((F + (T + T / 2 ^ 264) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexpFinal
  exact_mod_cast hpow

end SuperlinearMcsp.AppB
