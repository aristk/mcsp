/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Claims
import SuperlinearMcsp.Growth
import SuperlinearMcsp.Roots

namespace SuperlinearMcsp.RowClass

open Claims (lam lam_pos)

set_option exponentiation.threshold 300
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Convert the dyadic boundary and row bounds into a lower bound for the
class contribution, absorbing the row term and the logarithmic loss. -/
theorem transfer {d : ℕ} (hd : 0 < d) :
    ∃ N : ℕ, ∀ n h g w S : ℕ, N ≤ n → n / 2 ≤ h → g ≤ n.log2 →
      ∀ m : ℝ, 0 < m →
        lam * m * (2 : ℝ) ^ n / (2 * n) ≤ (2 : ℝ) ^ h * g →
        (2 : ℝ) ^ h * w ≤ m * (2 : ℝ) ^ n →
        (2 : ℝ) ^ h * (h : ℝ) ^ (1 + (d : ℝ)⁻¹) ≤
          (S : ℝ) + (2 : ℝ) ^ h * w →
        lam / 64 * m * (2 : ℝ) ^ n * (n : ℝ) ^ ((2 * (d : ℝ))⁻¹) ≤ (S : ℝ) := by
  obtain ⟨Nlog, hlog⟩ := Growth.polylog_absorbed (2 ^ 281) 1 (2 * d) (by omega)
  refine ⟨max 2 (2 ^ Nlog), ?_⟩
  intro n h g w S hn hhalf hg m hm hdyad hwidth hbudget
  have hn₂ : 2 ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hnpos : 0 < n := by omega
  have hnzero : n ≠ 0 := by omega
  have hLpos : 1 ≤ n.log2 := (Nat.le_log2 hnzero).2 hn₂
  have hLlarge : Nlog ≤ n.log2 := by
    apply (Nat.le_log2 hnzero).2
    exact le_trans (Nat.le_max_right _ _) hn
  have hpoly := hlog n.log2 hLlarge
  have hpoly' : 2 ^ 281 * (n.log2 + 1) ≤ 2 ^ (n.log2 / (2 * d)) := by
    simpa [pow_one] using hpoly
  let L : ℝ := n.log2
  let NR : ℝ := n
  let P : ℝ := (2 : ℝ) ^ n
  let H : ℝ := (2 : ℝ) ^ h
  let M : ℝ := m * P
  let α : ℝ := (d : ℝ)⁻¹
  let β : ℝ := ((2 * d : ℕ) : ℝ)⁻¹
  let p : ℝ := 1 + α
  let R : ℝ := NR ^ β
  have hNRpos : 0 < NR := by dsimp [NR]; exact_mod_cast hnpos
  have hLrealpos : 0 < L := by
    dsimp [L]
    exact_mod_cast (show 0 < n.log2 by omega)
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hHpos : 0 < H := by dsimp [H]; positivity
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMnonneg : 0 ≤ M := hMpos.le
  have hbetapos : 0 < β := by dsimp [β]; positivity
  have hbetanonneg : 0 ≤ β := hbetapos.le
  have hαpos : 0 < α := by dsimp [α]; positivity
  have hdR : 1 ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hαle : α ≤ 1 := by
    dsimp [α]
    exact inv_le_one_of_one_le₀ hdR
  have hpnonneg : 0 ≤ p := by dsimp [p]; linarith [hαpos]
  have hple : p ≤ 2 := by dsimp [p]; linarith [hαle]
  have hNRone : 1 ≤ NR := by
    dsimp [NR]
    exact_mod_cast (show 1 ≤ n by omega)
  have hRone : 1 ≤ R := by
    dsimp [R]
    exact Real.one_le_rpow hNRone hbetanonneg
  have hroot : ((2 ^ (n.log2 / (2 * d)) : ℕ) : ℝ) ≤ R := by
    simpa [R, NR, β, Nat.cast_mul] using
      (Roots.dyadic (n := n) (d := 2 * d) hnpos (by omega)).1
  have hpolyR : (2 : ℝ) ^ 281 * ((n.log2 + 1 : ℕ) : ℝ) ≤
      ((2 ^ (n.log2 / (2 * d)) : ℕ) : ℝ) := by
    exact_mod_cast hpoly'
  have hpolyRoot : (2 : ℝ) ^ 281 * ((n.log2 + 1 : ℕ) : ℝ) ≤ R :=
    le_trans hpolyR hroot
  have hcoeff : lam / 512 * (2 : ℝ) ^ 281 = 1 := by
    norm_num [Claims.lam]
  have hcoefNonneg : 0 ≤ lam / 512 := div_nonneg lam_pos.le (by norm_num : (0 : ℝ) ≤ 512)
  have hLroot : L ≤ lam / 512 * R := by
    have hmul := mul_le_mul_of_nonneg_left hpolyRoot hcoefNonneg
    dsimp [L]
    calc
      (n.log2 : ℝ) ≤ (n.log2 : ℝ) + 1 := by norm_num
      _ = lam / 512 * ((2 : ℝ) ^ 281 * ((n.log2 + 1 : ℕ) : ℝ)) := by
        rw [← mul_assoc, hcoeff]
        norm_num
      _ ≤ lam / 512 * R := hmul
  have hrootScale : 512 * L ≤ lam * R := by
    have hmul := mul_le_mul_of_nonneg_left hLroot (by norm_num : (0 : ℝ) ≤ 512)
    dsimp [L]
    nlinarith [hmul]
  have hscaleRatio : 16 ≤ lam * R / (32 * L) := by
    apply (le_div_iff₀ (by positivity : 0 < 32 * L)).2
    nlinarith [hrootScale]
  have hαeq : α = 2 * β := by
    dsimp [α, β]
    norm_num [Nat.cast_mul]
    field_simp
  have hαsq : NR ^ α = R ^ 2 := by
    have hexp : α = β * 2 := by rw [hαeq]; ring
    calc
      NR ^ α = NR ^ (β * 2) := by rw [hexp]
      _ = (NR ^ β) ^ (2 : ℝ) := by rw [← Real.rpow_mul (le_of_lt hNRpos)]
      _ = R ^ 2 := by
        calc
          (NR ^ β) ^ (2 : ℝ) = (NR ^ β) ^ (2 : ℕ) := Real.rpow_natCast _ _
          _ = R ^ 2 := rfl
  have htwice : (n : ℝ) ≤ 4 * (h : ℝ) := by
    have hnat : n ≤ 4 * h := by omega
    exact_mod_cast hnat
  have hbaseLe : NR / 4 ≤ (h : ℝ) := by
    dsimp [NR]
    nlinarith [htwice]
  have hpowCompare : (NR / 4) ^ p ≤ (h : ℝ) ^ p :=
    Real.rpow_le_rpow (by positivity) hbaseLe hpnonneg
  have hpowNonneg : 0 ≤ (NR / 4) ^ p := Real.rpow_nonneg (by positivity) p
  have hAupper : lam * m * P / (2 * NR) ≤ H * (g : ℝ) := by
    simpa [P, H, NR] using hdyad
  have hgL : (g : ℝ) ≤ L := by
    dsimp [L]
    exact_mod_cast hg
  have hAL : lam * m * P / (2 * NR) ≤ H * L :=
    le_trans hAupper (mul_le_mul_of_nonneg_left hgL hHpos.le)
  have hAdiv : (lam * m * P / (2 * NR)) / L ≤ H :=
    (div_le_iff₀ hLrealpos).2 hAL
  have hproduct :
      ((lam * m * P / (2 * NR)) / L) * (NR / 4) ^ p ≤ H * (h : ℝ) ^ p :=
    mul_le_mul hAdiv hpowCompare hpowNonneg hHpos.le
  have hbudgetR : H * (h : ℝ) ^ p ≤ (S : ℝ) + H * (w : ℝ) := by
    simpa [H, p] using hbudget
  have hcombined :
      ((lam * m * P / (2 * NR)) / L) * (NR / 4) ^ p ≤
        (S : ℝ) + H * (w : ℝ) := le_trans hproduct hbudgetR
  have hdivPow : (NR / 4) ^ p = NR * NR ^ α / (4 : ℝ) ^ p := by
    rw [show p = 1 + α by rfl, Real.div_rpow (le_of_lt hNRpos) (by norm_num)]
    rw [Real.rpow_add hNRpos, Real.rpow_one]
  have hsimpl :
      ((lam * m * P / (2 * NR)) / L) * (NR / 4) ^ p =
        lam * m * P * NR ^ α / (2 * (4 : ℝ) ^ p * L) := by
    rw [hdivPow]
    field_simp [ne_of_gt hNRpos, ne_of_gt hLrealpos]
  have h4pow : (4 : ℝ) ^ p ≤ 16 := by
    calc
      (4 : ℝ) ^ p ≤ (4 : ℝ) ^ 2 :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hple
      _ = 16 := by norm_num [Real.rpow_two]
  have hnumpos : 0 < lam * m * P * NR ^ α :=
    mul_pos (mul_pos (mul_pos lam_pos hm) hPpos) (Real.rpow_pos_of_pos hNRpos α)
  have hdenle : 2 * (4 : ℝ) ^ p * L ≤ 32 * L := by
    have hmul := mul_le_mul_of_nonneg_right h4pow hLrealpos.le
    nlinarith [hmul]
  have hfrac :
      lam * m * P * NR ^ α / (32 * L) ≤
        lam * m * P * NR ^ α / (2 * (4 : ℝ) ^ p * L) :=
    div_le_div_of_nonneg_left hnumpos.le (by positivity) hdenle
  have hstrong : 16 * M * R ≤ lam * m * P * NR ^ α / (32 * L) := by
    calc
      16 * M * R = 16 * (M * R) := by ring
      _ ≤ (lam * R / (32 * L)) * (M * R) :=
        mul_le_mul_of_nonneg_right hscaleRatio (mul_nonneg hMnonneg (by positivity))
      _ = lam * m * P * NR ^ α / (32 * L) := by
        rw [show NR ^ α = R ^ 2 by exact hαsq]
        dsimp [M]
        field_simp [ne_of_gt hLrealpos]
  have hSplus : 16 * M * R ≤ (S : ℝ) + H * (w : ℝ) := by
    calc
      16 * M * R ≤ lam * m * P * NR ^ α / (32 * L) := hstrong
      _ ≤ lam * m * P * NR ^ α / (2 * (4 : ℝ) ^ p * L) := hfrac
      _ = ((lam * m * P / (2 * NR)) / L) * (NR / 4) ^ p := hsimpl.symm
      _ ≤ (S : ℝ) + H * (w : ℝ) := hcombined
  have hwidthR : H * (w : ℝ) ≤ M := by simpa [H, M, P] using hwidth
  have hsmallCoeff : lam / 64 ≤ 1 := by nlinarith [Claims.small]
  have hsmallM : lam / 64 * M ≤ M := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmallCoeff hMnonneg
  have htargetSmall : lam / 64 * M * R ≤ M * R := by
    calc
      lam / 64 * M * R = (lam / 64 * M) * R := by ring
      _ ≤ M * R := mul_le_mul_of_nonneg_right hsmallM (by positivity)
  have hMleMR : M ≤ M * R := by
    calc
      M = M * 1 := by ring
      _ ≤ M * R := mul_le_mul_of_nonneg_left hRone hMnonneg
  have hgoalPlus : lam / 64 * M * R + M ≤ 16 * M * R := by
    have htwice : lam / 64 * M * R + M ≤ M * R + M * R :=
      add_le_add htargetSmall hMleMR
    have hMRnonneg : 0 ≤ M * R := mul_nonneg hMnonneg (by positivity)
    calc
      lam / 64 * M * R + M ≤ M * R + M * R := htwice
      _ = 2 * (M * R) := by ring
      _ ≤ 16 * (M * R) := by nlinarith
      _ = 16 * M * R := by ring
  have hSplusM : 16 * M * R ≤ (S : ℝ) + M :=
    le_trans hSplus (add_le_add (le_of_eq rfl) hwidthR)
  have hfinalM : lam / 64 * M * R ≤ (S : ℝ) := by linarith [hgoalPlus, hSplusM]
  have hβ : β = (2 * (d : ℝ))⁻¹ := by
    dsimp [β]
    rw [Nat.cast_mul]
    norm_num
  rw [← hβ]
  convert hfinalM using 1
  ring

end SuperlinearMcsp.RowClass
