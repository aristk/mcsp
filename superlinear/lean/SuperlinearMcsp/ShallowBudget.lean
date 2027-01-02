/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBudgetPowers

/-!
# Budget for the shallow boundary construction
-/

namespace SuperlinearMcsp.Shallow

private theorem pow_two_ge_32_mul (k : ℕ) (hk : 8 ≤ k) :
    32 * k ≤ 2 ^ k := by
  refine Nat.le_induction (m := 8) ?_ ?_ k hk
  · norm_num
  · intro j hj ih
    calc
      32 * (j + 1) ≤ 2 * (32 * j) := by omega
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) := by simp [Nat.pow_succ, Nat.mul_comm]

private theorem log2_le_div32 {n : ℕ} (hn : 256 ≤ n) :
    32 * Nat.log2 n ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hk8 : 8 ≤ Nat.log2 n := by
    apply (Nat.le_log2 hn0).2
    norm_num at hn ⊢
    omega
  exact (pow_two_ge_32_mul (Nat.log2 n) hk8).trans (Nat.log2_self_le hn0)

set_option maxHeartbeats 5000000 in
/-- A finite shallow boundary budget, with explicit logarithmic slack. -/
theorem budget : ∃ K N : ℕ, ∀ n h r w F : ℕ, N ≤ n → h + r = n →
    r ≤ 5 * Nat.log2 n + 2 → n ≤ w →
    2 ^ h * w + F + 2 ^ h * w ≤ 2 ^ n →
    ∀ c : ℝ,
      ((2 ^ h * w + F : ℕ) : ℝ) + 8 * (2 : ℝ) ^ h * n +
        (K : ℝ) * Nat.log2 n * (2 : ℝ) ^ n / n ≤ c * (2 : ℝ) ^ n →
      ∃ t v B : ℕ,
        32 ≤ t ∧ t ≤ r ∧ r ≤ 8 * t ∧ n ≤ 2 ^ r ∧ 2 * r + 4 ≤ h ∧
        0 < v ∧ v ≤ 2 ^ t ∧ 0 < B ∧ B ≤ 2 ^ (r - t + 1) ∧
        w + F / 2 ^ h + 1 ≤ B * v ∧
        B * 2 ^ v * 2 ^ (t + 6) + 2 ^ (t + 4) +
          2 ^ h * (B - 1) + 7 * 2 ^ h ≤
            ⌊c * (2 : ℝ) ^ n / n⌋₊ := by
  rcases SuperlinearMcsp.Growth.polylog_absorbed 64 3 1 (by omega)
    with ⟨Ngrowth, hgrowth⟩
  refine ⟨32, max (2 ^ 34) Ngrowth, ?_⟩
  intro n h r w F hn hEq hr hw hspace c hcost
  have hnLarge : 2 ^ 34 ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hnGrowth : Ngrowth ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hpoly := hgrowth n hnGrowth
  let L : ℕ := Nat.log2 n
  let v : ℕ := n - 12 * L
  let t : ℕ := Nat.log2 (v - 1) + 1
  let A : ℕ := w + F / 2 ^ h + 1
  let B : ℕ := A / v + 1
  let Xn : ℕ := 2 ^ h * w + F
  let X : ℝ := (Xn : ℝ)
  let H : ℝ := (2 ^ h : ℕ)
  let P : ℝ := (2 : ℝ) ^ n
  let NR : ℝ := n
  let LR : ℝ := L
  have hn0 : n ≠ 0 := by omega
  have hLlow : 34 ≤ L := by
    apply (Nat.le_log2 hn0).2
    simpa [L] using hnLarge
  have hlog32 : 32 * L ≤ n := by
    dsimp [L]
    exact log2_le_div32 (by omega)
  have h12L : 12 * L ≤ n := by omega
  have h24L2 : 24 * L + 2 ≤ n := by omega
  have hNpos : 0 < n := by omega
  have hNRpos : 0 < NR := by dsimp [NR]; exact_mod_cast hNpos
  have hLRpos : 0 < LR := by
    dsimp [LR]
    exact_mod_cast (show 0 < L by omega)
  have hLRone : 1 ≤ LR := by
    dsimp [LR]
    exact_mod_cast (show 1 ≤ L by omega)
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hXnonneg : 0 ≤ X := by dsimp [X, Xn]; positivity
  have hXupperNat : Xn ≤ 2 ^ n := by omega
  have hXupper : X ≤ P := by
    dsimp [X, P]
    exact_mod_cast hXupperNat
  have hvle : v ≤ n := by dsimp [v]; omega
  have hvhalf : n / 2 ≤ v := by dsimp [v]; omega
  have hvlarge : 2 ^ 33 ≤ v := by omega
  have hvminuslarge : 2 ^ 31 ≤ v - 1 := by omega
  have hvpos : 0 < v := by omega
  have hvminuspos : v - 1 ≠ 0 := by omega
  have htlarge : 32 ≤ t := by
    dsimp [t]
    have hlogv : 31 ≤ Nat.log2 (v - 1) :=
      (Nat.le_log2 hvminuspos).2 hvminuslarge
    omega
  have hvpowlow : 2 ^ (t - 1) ≤ v - 1 := by
    dsimp [t]
    simpa using Nat.log2_self_le hvminuspos
  have hvpowle : 2 ^ t ≤ 2 * (v - 1) := by
    dsimp [t]
    rw [Nat.pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 (Nat.log2_self_le hvminuspos)
  have hvtle : v ≤ 2 ^ t := by
    have hlogv := (Nat.log2_eq_iff hvminuspos).1
      (rfl : Nat.log2 (v - 1) = Nat.log2 (v - 1))
    dsimp [t]
    omega
  have hvhalfminus : n / 2 ≤ v - 1 := by
    have htwice : n ≤ 2 * (v - 1) := by
      dsimp [v]
      omega
    omega
  have hpowhalfn : 2 ^ (L - 1) ≤ n / 2 := by
    have hpowL : 2 ^ L ≤ n := by
      dsimp [L]
      exact Nat.log2_self_le hn0
    have hpowSucc : 2 * 2 ^ (L - 1) ≤ n := by
      have hident : 2 ^ L = 2 * 2 ^ (L - 1) := by
        rw [show L = (L - 1) + 1 by omega, Nat.pow_succ]
        simp [Nat.mul_comm]
      rw [← hident]
      exact hpowL
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2
    simpa [Nat.mul_comm] using hpowSucc
  have hlogvlow : L - 1 ≤ Nat.log2 (v - 1) :=
    (Nat.le_log2 hvminuspos).2 (le_trans hpowhalfn hvhalfminus)
  have htgeL : L ≤ t := by dsimp [t]; omega
  have hpowNupper : n ≤ 2 ^ (L + 1) := by
    dsimp [L]
    have hlog := (Nat.log2_eq_iff hn0).1 (rfl : Nat.log2 n = Nat.log2 n)
    omega
  have h2wle : 2 * w ≤ 2 ^ r := by
    have hpowEq : 2 ^ n = 2 ^ h * 2 ^ r := by
      calc
        2 ^ n = 2 ^ (h + r) := by rw [hEq]
        _ = 2 ^ h * 2 ^ r := by rw [← Nat.pow_add]
    have hdrop : 2 ^ h * w + 2 ^ h * w ≤ 2 ^ n := by omega
    have hmul : 2 ^ h * (2 * w) ≤ 2 ^ h * 2 ^ r := by
      calc
        2 ^ h * (2 * w) = 2 ^ h * w + 2 ^ h * w := by ring
        _ ≤ 2 ^ n := hdrop
        _ = 2 ^ h * 2 ^ r := hpowEq
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide : 0 < 2))
  have hdivF : 2 ^ h * (F / 2 ^ h) ≤ F := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self F (2 ^ h)
  have hscaledNat : 2 ^ h * (2 * w + F / 2 ^ h) ≤ 2 ^ n := by
    calc
      2 ^ h * (2 * w + F / 2 ^ h) =
          2 ^ h * w + 2 ^ h * w + 2 ^ h * (F / 2 ^ h) := by ring
      _ ≤ 2 ^ h * w + 2 ^ h * w + F := Nat.add_le_add_left hdivF _
      _ ≤ 2 ^ n := by omega
  have hscaledEq : 2 ^ n = 2 ^ h * 2 ^ r := by
    calc
      2 ^ n = 2 ^ (h + r) := by rw [hEq]
      _ = 2 ^ h * 2 ^ r := by rw [← Nat.pow_add]
  have hspaceQuot : 2 * w + F / 2 ^ h ≤ 2 ^ r := by
    exact Nat.le_of_mul_le_mul_left
      (calc
        2 ^ h * (2 * w + F / 2 ^ h) ≤ 2 ^ n := hscaledNat
        _ = 2 ^ h * 2 ^ r := hscaledEq)
      (Nat.pow_pos (by decide : 0 < 2))
  have hnPowR : n ≤ 2 ^ r := by omega
  have hLplusPow : 2 ^ (L + 1) ≤ 2 ^ r := by
    calc
      2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ]; ring
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (by dsimp [L]; exact Nat.log2_self_le hn0)
      _ ≤ 2 * w := Nat.mul_le_mul_left 2 hw
      _ ≤ 2 ^ r := h2wle
  have hLplusR : L + 1 ≤ r := by
    by_contra hbad
    have hrlt : r < L + 1 := by omega
    have hpowlt : 2 ^ r < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) hrlt
    omega
  have hlogvupper : Nat.log2 (v - 1) ≤ L := by
    apply (Nat.le_log2 hn0).2
    exact le_trans (Nat.log2_self_le hvminuspos) (by omega)
  have htleR : t ≤ r := by dsimp [t]; omega
  have hrt : r ≤ 8 * t := by omega
  have hhr : 2 * r + 4 ≤ h := by omega
  have hAplus : A + 2 ^ (t - 1) ≤ 2 ^ r := by
    have hpowplusW : 2 ^ (t - 1) + 1 ≤ w := by omega
    dsimp [A]
    omega
  have hcapPos : 0 < 2 ^ (r - t + 1) := Nat.pow_pos (by omega)
  have hcapEq : 2 ^ (r - t + 1) * 2 ^ (t - 1) = 2 ^ r := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hcapSubEq :
      (2 ^ (r - t + 1) - 1) * 2 ^ (t - 1) + 2 ^ (t - 1) = 2 ^ r := by
    have hc : 1 ≤ 2 ^ (r - t + 1) := by omega
    calc
      (2 ^ (r - t + 1) - 1) * 2 ^ (t - 1) + 2 ^ (t - 1) =
          ((2 ^ (r - t + 1) - 1) + 1) * 2 ^ (t - 1) := by rw [Nat.add_mul]; simp
      _ = 2 ^ (r - t + 1) * 2 ^ (t - 1) := by rw [Nat.sub_add_cancel hc]
      _ = 2 ^ r := hcapEq
  have hcapmul : A ≤ (2 ^ (r - t + 1) - 1) * v := by
    have hpv : 2 ^ (t - 1) ≤ v := by omega
    have hmulv := Nat.mul_le_mul_left (2 ^ (r - t + 1) - 1) hpv
    have hAbase : A ≤ (2 ^ (r - t + 1) - 1) * 2 ^ (t - 1) := by
      rw [← hcapSubEq] at hAplus
      exact Nat.le_of_add_le_add_right hAplus
    exact le_trans hAbase hmulv
  have hAcap : A < 2 ^ (r - t + 1) * v := by
    have hstep : (2 ^ (r - t + 1) - 1) * v < 2 ^ (r - t + 1) * v := by
      have hceq : (2 ^ (r - t + 1) - 1) + 1 = 2 ^ (r - t + 1) :=
        Nat.sub_add_cancel (by omega)
      calc
        (2 ^ (r - t + 1) - 1) * v <
            ((2 ^ (r - t + 1) - 1) + 1) * v :=
          Nat.mul_lt_mul_of_pos_right (by omega) hvpos
        _ = 2 ^ (r - t + 1) * v := by rw [hceq]
    exact lt_of_le_of_lt hcapmul hstep
  have hBcap : B ≤ 2 ^ (r - t + 1) := by
    have hdiv : A / v < 2 ^ (r - t + 1) :=
      (Nat.div_lt_iff_lt_mul hvpos).2 hAcap
    dsimp [B]
    omega
  have hBv : A ≤ B * v := by
    have hdiv : A < (A / v + 1) * v :=
      (Nat.div_lt_iff_lt_mul hvpos).1 (Nat.lt_succ_self (A / v))
    dsimp [B]
    omega
  have hBsub : B - 1 = A / v := by simp [B]
  have hcostNat : B * 2 ^ v * 2 ^ (t + 6) * n ^ 2 ≤ 2 ^ n :=
    SuperlinearMcsp.Shallow.dyadic_payload_bound n L r v t B
      (by omega) hr (by rfl) h12L htleR hBcap hpowNupper
  have hpowt' : 2 ^ t ≤ 2 * n := le_trans hvpowle (by omega)
  have hsmallNat : 2 ^ (t + 4) * n ^ 2 ≤ 2 ^ n :=
    SuperlinearMcsp.Shallow.linear_payload_bound n t hpowt'
      (by simpa using hpoly)
  have hQhead :
      ((B * 2 ^ v * 2 ^ (t + 6) : ℕ) : ℝ) ≤ LR * P / NR ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hNRpos)).2
    have hcast :
        ((B * 2 ^ v * 2 ^ (t + 6) : ℕ) : ℝ) * NR ^ 2 ≤ P := by
      change ((B * 2 ^ v * 2 ^ (t + 6) : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n
      exact_mod_cast hcostNat
    have hlogpow : P ≤ LR * P := by
      nlinarith [mul_le_mul_of_nonneg_right hLRone (le_of_lt hPpos)]
    calc
      ((B * 2 ^ v * 2 ^ (t + 6) : ℕ) : ℝ) * NR ^ 2 ≤ P := hcast
      _ ≤ LR * P := hlogpow
  have hsmallHead :
      ((2 ^ (t + 4) : ℕ) : ℝ) ≤ LR * P / NR ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hNRpos)).2
    have hcast : ((2 ^ (t + 4) : ℕ) : ℝ) * NR ^ 2 ≤ P := by
      change ((2 ^ (t + 4) : ℕ) : ℝ) * (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n
      exact_mod_cast hsmallNat
    have hlogpow : P ≤ LR * P := by
      nlinarith [mul_le_mul_of_nonneg_right hLRone (le_of_lt hPpos)]
    exact le_trans hcast hlogpow
  have hdivFloor :
      ((A / v : ℕ) : ℝ) ≤ (A : ℝ) / (v : ℝ) := by
    have hdivmul : A / v * v ≤ A := Nat.div_mul_le_self A v
    have hdivmulR : ((A / v : ℕ) : ℝ) * (v : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast hdivmul
    exact (le_div_iff₀ (by exact_mod_cast hvpos : (0 : ℝ) < (v : ℝ))).2 hdivmulR
  have hdivFreal : (H * (A : ℝ)) ≤ X + H := by
    have hnumNat : 2 ^ h * A ≤ Xn + 2 ^ h := by
      dsimp [A, Xn]
      calc
        2 ^ h * (w + F / 2 ^ h + 1) =
            2 ^ h * w + 2 ^ h * (F / 2 ^ h) + 2 ^ h := by ring
        _ ≤ 2 ^ h * w + F + 2 ^ h := by omega
    dsimp [H, X]
    exact_mod_cast hnumNat
  have hBmain :
      ((2 ^ h * (B - 1) : ℕ) : ℝ) ≤ (X + H) / (v : ℝ) := by
    have hBdiv : ((B - 1 : ℕ) : ℝ) ≤ (A : ℝ) / (v : ℝ) := by
      rw [hBsub]
      exact hdivFloor
    have hmul := mul_le_mul_of_nonneg_left hBdiv (show 0 ≤ H by positivity)
    have hmulEq : H * ((A : ℝ) / (v : ℝ)) = H * (A : ℝ) / (v : ℝ) := by
      field_simp [ne_of_gt (by exact_mod_cast hvpos : (0 : ℝ) < (v : ℝ))]
    calc
      ((2 ^ h * (B - 1) : ℕ) : ℝ) = H * ((B - 1 : ℕ) : ℝ) := by norm_num [H]
      _ ≤ H * ((A : ℝ) / (v : ℝ)) := hmul
      _ = H * (A : ℝ) / (v : ℝ) := hmulEq
      _ ≤ (X + H) / (v : ℝ) :=
        div_le_div_of_nonneg_right hdivFreal (by positivity)
  have hVpos : 0 < (v : ℝ) := by exact_mod_cast hvpos
  have hVone : 1 ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
  have hdivSplit : (X + H) / (v : ℝ) ≤ X / (v : ℝ) + H := by
    have hnum : X + H ≤ X + H * (v : ℝ) := by
      have := mul_le_mul_of_nonneg_left hVone (show 0 ≤ H by positivity)
      nlinarith
    calc
      (X + H) / (v : ℝ) ≤ (X + H * (v : ℝ)) / (v : ℝ) :=
        div_le_div_of_nonneg_right hnum (le_of_lt hVpos)
      _ = X / (v : ℝ) + H := by field_simp [ne_of_gt hVpos]
  have hdeltaNat : n - v = 12 * L := by dsimp [v]; omega
  have hdelta : NR - (v : ℝ) = 12 * LR := by
    dsimp [NR, LR]
    exact_mod_cast hdeltaNat
  have hNle2V : NR ≤ 2 * (v : ℝ) := by
    have hnat : n ≤ 2 * v := by omega
    dsimp [NR]
    exact_mod_cast hnat
  have hcoef : 12 * LR / (NR * (v : ℝ)) ≤ 24 * LR / NR ^ 2 := by
    apply (div_le_div_iff₀ (mul_pos hNRpos hVpos) (sq_pos_of_pos hNRpos)).2
    have hmul := mul_le_mul_of_nonneg_left hNle2V
      (mul_nonneg (by positivity : 0 ≤ 12 * LR) (le_of_lt hNRpos))
    nlinarith
  have hratioId : X / (v : ℝ) =
      X / NR + X * (12 * LR / (NR * (v : ℝ))) := by
    rw [← hdelta]
    field_simp [ne_of_gt hNRpos, ne_of_gt hVpos]
    ring
  have hratio : X / (v : ℝ) ≤ X / NR + 24 * LR * P / NR ^ 2 := by
    have hcoefNonneg : 0 ≤ 12 * LR / (NR * (v : ℝ)) := by positivity
    have hmulX := mul_le_mul_of_nonneg_right hXupper hcoefNonneg
    have hmulCoef := mul_le_mul_of_nonneg_left hcoef (le_of_lt hPpos)
    calc
      X / (v : ℝ) = X / NR + X * (12 * LR / (NR * (v : ℝ))) := hratioId
      _ ≤ X / NR + P * (12 * LR / (NR * (v : ℝ))) := by
        nlinarith only [hmulX]
      _ ≤ X / NR + P * (24 * LR / NR ^ 2) := by nlinarith [hmulCoef]
      _ = X / NR + 24 * LR * P / NR ^ 2 := by
        congr 1
        field_simp [ne_of_gt hNRpos]

  have hmain :
      ((2 ^ h * (B - 1) + 7 * 2 ^ h : ℕ) : ℝ) ≤
        X / NR + 24 * LR * P / NR ^ 2 + 8 * H := by
    have hseven : ((7 * 2 ^ h : ℕ) : ℝ) = 7 * H := by norm_num [H]
    calc
      ((2 ^ h * (B - 1) + 7 * 2 ^ h : ℕ) : ℝ) =
          ((2 ^ h * (B - 1) : ℕ) : ℝ) + 7 * H := by simp [hseven]
      _ ≤ (X + H) / (v : ℝ) + 7 * H := by nlinarith [hBmain]
      _ ≤ X / (v : ℝ) + 8 * H := by nlinarith [hdivSplit]
      _ ≤ X / NR + 24 * LR * P / NR ^ 2 + 8 * H := by linarith [hratio]
  have hinput : X + 8 * H * NR + 32 * LR * P / NR ≤ c * P := by
    simpa [X, Xn, H, LR, P, NR] using hcost
  have hscaledCost :
      X / NR + 8 * H + 32 * LR * P / NR ^ 2 ≤ c * P / NR := by
    apply (le_div_iff₀ hNRpos).2
    calc
      (X / NR + 8 * H + 32 * LR * P / NR ^ 2) * NR =
          X + 8 * H * NR + 32 * LR * P / NR := by
            field_simp [ne_of_gt hNRpos]
      _ ≤ c * P := hinput
  have htotal :
      ((B * 2 ^ v * 2 ^ (t + 6) + 2 ^ (t + 4) +
        2 ^ h * (B - 1) + 7 * 2 ^ h : ℕ) : ℝ) ≤ c * P / NR := by
    have hsumCast :
        ((B * 2 ^ v * 2 ^ (t + 6) + 2 ^ (t + 4) +
          2 ^ h * (B - 1) + 7 * 2 ^ h : ℕ) : ℝ) =
          ((B * 2 ^ v * 2 ^ (t + 6) : ℕ) : ℝ) +
          (2 ^ (t + 4) : ℕ) +
          ((2 ^ h * (B - 1) + 7 * 2 ^ h : ℕ) : ℝ) := by
            norm_num [Nat.cast_add, Nat.cast_mul]
            ring
    rw [hsumCast]
    calc
      _ ≤ LR * P / NR ^ 2 + LR * P / NR ^ 2 +
          (X / NR + 24 * LR * P / NR ^ 2 + 8 * H) := by
        nlinarith [hQhead, hsmallHead, hmain]
      _ ≤ X / NR + 8 * H + 32 * LR * P / NR ^ 2 := by
        have hHeadNonneg : 0 ≤ LR * P / NR ^ 2 := by positivity
        rw [show 24 * LR * P / NR ^ 2 = 24 * (LR * P / NR ^ 2) by ring,
          show 32 * LR * P / NR ^ 2 = 32 * (LR * P / NR ^ 2) by ring]
        linarith only [hHeadNonneg]
      _ ≤ c * P / NR := hscaledCost
  have hfloor :
      B * 2 ^ v * 2 ^ (t + 6) + 2 ^ (t + 4) +
        2 ^ h * (B - 1) + 7 * 2 ^ h ≤ ⌊c * (2 : ℝ) ^ n / n⌋₊ := by
    apply Nat.le_floor
    simpa [P, NR] using htotal
  refine ⟨t, v, B, htlarge, htleR, hrt, hnPowR, hhr,
    hvpos, ?_, by omega, hBcap, ?_, hfloor⟩
  · exact hvtle
  · dsimp [A] at hBv ⊢
    exact hBv

end SuperlinearMcsp.Shallow
