/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CodeMatrices
import DenseMcsp.Lemma9Num
import DenseMcsp.Lemma9Params

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# Lemma 9 for the parameters of the paper
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank Finset Module
open scoped Classical

theorem CondenserProp.mono' {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup F] [Module K F] {Ξ : Type*} [Fintype Ξ] {Bm : Ξ → F →ₗ[K] E} {R : ℕ}
    {ε ε' : ℝ} (h : CondenserProp Bm R ε) (hle : ε ≤ ε') : CondenserProp Bm R ε' := fun V hV =>
  (h V hV).trans (mul_le_mul_of_nonneg_right hle (by positivity))

theorem lin_le_two_pow {u : ℕ} (hu : 40 ≤ u) : 5 * u + 12 ≤ 2 ^ (u - 10) := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : n + 1 - 10 = (n - 10) + 1 := by omega
    rw [this, pow_succ]
    omega

theorem lemma9_inst (u s R : ℕ) (hu : 40 ≤ u) (hs : u + 26 ≤ s) (hR : R ≤ 2 ^ (13 * u + 14 + s)) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (_ : DecidableEq Ξ) (_ : Inhabited Ξ) (p t N : ℕ)
      (eN : (Fin (13 * u + 14 + s) → Bool) ≃ Fin N)
      (enc : Ξ → Fin p → ZMod 2)
      (Am : Ξ → (Fin t → ZMod 2) →ₗ[ZMod 2] ((Fin (13 * u + 14 + s) → Bool) → ZMod 2))
      (Pm : (Fin (p + t) → ZMod 2) → (Fin N → ZMod 2)) (c : ℕ),
      p + t ≤ R + 2 ^ (12 * u + 15 + s) ∧
      CondenserProp Am R ((1 / 2 : ℝ) ^ (2 ^ s)) ∧
      (∀ ξ y, Pm (Fin.append (enc ξ) y) = fun i => Am ξ y (eN.symm i)) ∧
      StoreCost Pm c ∧ c ≤ 2 ^ (7 * u + 50) * 2 ^ (13 * u + 14 + s) := by
  -- parameters
  set L : ℕ := 2 ^ (8 * u + 2 + s) with hL
  set b : ℕ := 2 ^ (6 * u + s) with hb
  set c0 : ℕ := L - b with hc0
  have hbL : b ≤ L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hbc : b + c0 = L := by omega
  set P : ℕ := 2 ^ (4 * u) with hP
  set rg : ℕ := 5 * u + 12 with hrg
  set rg' : ℕ := 2 * u with hrg'
  set B : ℕ := 2 ^ (3 * u + 10) with hB
  set j : ℕ := 2 ^ (11 * u + 20 + s) with hj
  set M' : ℕ := 2 ^ (13 * u + 14 + s) with hM'
  set κ' : ℕ := 2 ^ (11 * u + 15 + s) with hκ'
  set N0 : ℕ := 2 ^ (11 * u + 14 + s) with hN0
  set m : ℕ := B * b with hm
  have hmpos : 0 < m := by positivity
  have hmval : m = 2 ^ (9 * u + 10 + s) := by
    rw [hm, hB, hb, ← pow_add]; congr 1; ring
  set T : ℕ := Tpar R κ' m with hT
  have hTpos : 0 < T := Tpar_pos _ _ _
  have hMm : M' = 2 ^ (4 * u + 4) * m := by
    rw [hM', hmval, ← pow_add]; congr 1; ring
  have hTle : T ≤ 2 ^ (4 * u + 4) := Tpar_le hmpos (by positivity) (hMm ▸ hR)
  have hcard_κP : (2 ^ (4 * u + 2 + s)) * P = b + c0 := by
    rw [hbc, hL, hP, ← pow_add]; congr 1; ring
  let κ : Type := Fin (2 ^ (4 * u + 2 + s))
  let eκP : κ × Fin P ≃ Fin (b + c0) := finProdFinEquiv.trans (finCongr hcard_κP)
  have hcodeL : CodeAtT (b + c0) := by rw [hbc]; exact codeAtT_pow _
  obtain ⟨Dm, Em, cD, cE, hint, hD, hcD, hE, hcE⟩ := lemma9_codes b c0 hcodeL eκP
  have hcardι : Fintype.card (κ × (Fin rg → ZMod 2) × Fin P) = M' := by
    simp only [κ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, hP, hrg, hM']
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hcardβ : Fintype.card (Fin j × (Fin rg' → ZMod 2)) = 64 * M' := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card, hj, hrg', hM']
    rw [← pow_add, show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_add]; congr 1; ring
  let eι' : (κ × (Fin rg → ZMod 2) × Fin P) ≃ Fin M' := Fintype.equivFinOfCardEq hcardι
  let eblk : Fin j × (Fin rg' → ZMod 2) ≃ Fin (64 * M') := Fintype.equivFinOfCardEq hcardβ
  have hcardμ : Fintype.card (Fin (13 * u + 14 + s) → Bool) = M' := by
    simp [hM']
  let eι : (κ × (Fin rg → ZMod 2) × Fin P) ≃ (Fin (13 * u + 14 + s) → Bool) :=
    Fintype.equivOfCardEq (hcardι.trans hcardμ.symm)
  obtain ⟨Ec, cF, hEc, hF, hcF⟩ := lemma9_final_code (codeAtT_pow (13 * u + 14 + s)) eι' eblk
  have hEc' : ∀ x, x ≠ 0 → 8 * M' ≤ (univ.filter fun p : Fin j × (Fin rg' → ZMod 2) => Ec x p ≠ 0).card := hEc
  have hcardG : Fintype.card (Fin rg → ZMod 2) = 2 ^ (5 * u + 12) := by simp [hrg]
  have hh2b : (2 * (b : ℝ)) ≤ (N0 : ℝ) / Fintype.card (Fin rg → ZMod 2) - 2 * (b : ℝ) := by
    rw [hcardG]
    push_cast
    have : (N0 : ℝ) / 2 ^ (5 * u + 12) = 4 * b := by
      rw [hN0, hb]
      push_cast
      rw [div_eq_iff (by positivity), mul_assoc, ← pow_add]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
      congr 1; ring
    rw [this]; linarith
  have hhκ : N0 + B * Fintype.card (κ × Fin P) ≤ κ' := by
    simp only [κ, Fintype.card_prod, Fintype.card_fin]
    rw [hN0, hκ', hB, hP, ← pow_add, ← pow_add]
    have h1 : 2 ^ (11 * u + 14 + s) = 2 ^ (11 * u + 14 + s) := rfl
    have h2 : 2 ^ (3 * u + 10 + (4 * u + 2 + s + 4 * u)) = 2 ^ (11 * u + 12 + s) := by congr 1; ring
    have h3 : 2 ^ (11 * u + 15 + s) = 2 * 2 ^ (11 * u + 14 + s) := by
      rw [show 11 * u + 15 + s = (11 * u + 14 + s) + 1 by ring, pow_succ]; ring
    have h4 : 2 ^ (11 * u + 12 + s) ≤ 2 ^ (11 * u + 14 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hhTm : R ≤ κ' + T * (B * b) := by
    have := Tpar_covers (R := R) (κ' := κ') hmpos
    rw [hm] at this
    simpa [hT, hm] using this
  obtain ⟨enc, Am, Pm, c, hcond, hPm, hSC, hcdef⟩ := seeded_data (κ := κ) (ι' := Fin (64 * (b + c0)))
    (P := P) (rg := rg) (rg' := rg') (T := T) (B := B) (j := j) (b := b) hTpos (by positivity)
    (by positivity) Dm Em hint N0 κ' (ε := 2 * (b : ℝ)) (by positivity) hh2b hhκ Ec (8 * M') hEc' R
    hhTm eι hD hE hF
  have heps : (T : ℝ) * (B * Real.exp (-2 * (2 * (b : ℝ)) ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2)) +
        B * (1 / 2 : ℝ) ^ b) +
      2 ^ κ' * Real.exp (-(((8 * M' : ℕ) : ℝ) / Fintype.card (Fin rg' → ZMod 2))) ≤
      (1 / 2 : ℝ) ^ (2 ^ s) := by
    have e1 : -2 * (2 * (b : ℝ)) ^ 2 / (Fintype.card κ * (P : ℝ) ^ 2) = -((2 * 2 ^ s : ℕ) : ℝ) := by
      simp only [κ, Fintype.card_fin, hb, hP]
      push_cast
      rw [div_eq_iff (by positivity)]
      ring
    have e2 : (((8 * M' : ℕ) : ℝ) / Fintype.card (Fin rg' → ZMod 2)) =
        ((8 * 2 ^ (11 * u + 14 + s) : ℕ) : ℝ) := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, hrg', hM']
      push_cast
      rw [div_eq_iff (by positivity)]
      ring
    rw [e1, e2]
    have := eps_bound u s T (by omega) hs hTle
    simpa [hB, hb, hκ'] using this
  refine ⟨Seeds κ (Fin (64 * (b + c0))) rg rg' T B j, inferInstance, inferInstance, inferInstance,
    Fintype.card (SeedIdx κ (Fin (64 * (b + c0))) rg rg' T B j),
    Fintype.card (ObsIdx T B j b), Fintype.card (Fin (13 * u + 14 + s) → Bool),
    Fintype.equivFin _, enc, Am, Pm, c, ?_, hcond.mono' heps, hPm, hSC, ?_⟩
  · have hlin := lin_le_two_pow hu
    have hlin2 : 2 * u + 1 ≤ 2 ^ (u - 10) := by omega
    have hsd : Fintype.card (SeedIdx κ (Fin (64 * (b + c0))) rg rg' T B j) +
        Fintype.card (ObsIdx T B j b) = T * (64 * (b + c0)) +
          (T * (B * (2 ^ (4 * u + 2 + s) * rg)) + j * rg') + (T * m + j) := by
      simp only [SeedIdx, ObsIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, κ, hm]
    have hTm := Tpar_mul_le (R := R) (κ' := κ') hmpos
    have hpow : ∀ x y : ℕ, 2 ^ x * 2 ^ y = 2 ^ (x + y) := fun x y => (pow_add 2 x y).symm
    have h1 : T * (64 * (b + c0)) ≤ 2 ^ (12 * u + 12 + s) := by
      have e64 : 64 * (b + c0) = 2 ^ (8 * u + 8 + s) := by
        rw [hbc, hL, show 8 * u + 8 + s = (8 * u + 2 + s) + 6 by ring, pow_add]; ring
      rw [e64]
      calc T * 2 ^ (8 * u + 8 + s) ≤ 2 ^ (4 * u + 4) * 2 ^ (8 * u + 8 + s) :=
            Nat.mul_le_mul_right _ hTle
        _ = 2 ^ (12 * u + 12 + s) := by rw [hpow]; congr 1; ring
    have h2 : T * (B * (2 ^ (4 * u + 2 + s) * rg)) ≤ 2 ^ (12 * u + 12 + s) := by
      calc T * (B * (2 ^ (4 * u + 2 + s) * rg))
          ≤ 2 ^ (4 * u + 4) * (2 ^ (3 * u + 10) * (2 ^ (4 * u + 2 + s) * 2 ^ (u - 10))) :=
            Nat.mul_le_mul hTle (Nat.mul_le_mul (le_of_eq hB) (Nat.mul_le_mul_left _ hlin))
        _ = 2 ^ (12 * u + 6 + s) := by
            rw [hpow, hpow, hpow]; congr 1; omega
        _ ≤ 2 ^ (12 * u + 12 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : j * rg' + j ≤ 2 ^ (12 * u + 12 + s) := by
      calc j * rg' + j = j * (2 * u + 1) := by rw [hrg']; ring
        _ ≤ 2 ^ (11 * u + 20 + s) * 2 ^ (u - 10) := Nat.mul_le_mul (le_of_eq hj) hlin2
        _ = 2 ^ (12 * u + 10 + s) := by rw [hpow]; congr 1; omega
        _ ≤ 2 ^ (12 * u + 12 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : m ≤ 2 ^ (12 * u + 12 + s) := by
      rw [hmval]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 2 ^ (12 * u + 12 + s) * 4 ≤ 2 ^ (12 * u + 15 + s) := by
      have e : 2 ^ (12 * u + 12 + s + 2) = 2 ^ (12 * u + 12 + s) * 4 := by rw [pow_add]; norm_num
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 12 * u + 12 + s + 2 ≤ 12 * u + 15 + s by omega)
      omega
    rw [hsd]
    linarith [h1, h2, h3, h4, h5, hTm]
  · rw [hcdef]
    have hpow : ∀ x y : ℕ, 2 ^ x * 2 ^ y = 2 ^ (x + y) := fun x y => (pow_add 2 x y).symm
    have cκ : Fintype.card κ = 2 ^ (4 * u + 2 + s) := by simp [κ]
    have cG : (2 : ℕ) ^ rg = 2 ^ (5 * u + 12) := rfl
    have cM : Fintype.card κ * 2 ^ rg * P = M' := by
      rw [cκ, cG, hP, hM', hpow, hpow]; congr 1; ring
    have cS : Fintype.card κ * (2 * 2 ^ rg) ≤ M' := by
      rw [cκ, cG, hM']
      calc 2 ^ (4 * u + 2 + s) * (2 * 2 ^ (5 * u + 12)) = 2 ^ (9 * u + 15 + s) := by
            rw [show 9 * u + 15 + s = (4 * u + 2 + s) + (5 * u + 12) + 1 by ring, pow_add, pow_add, pow_succ]; ring
        _ ≤ 2 ^ (13 * u + 14 + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have cJ1 : Fintype.card (Fin j) * (2 * 2 ^ rg') = 128 * M' := by
      rw [Fintype.card_fin, hj, hrg', hM']
      rw [show 11 * u + 20 + s = (11 * u + 20 + s) from rfl]
      calc 2 ^ (11 * u + 20 + s) * (2 * 2 ^ (2 * u)) = 2 ^ (13 * u + 21 + s) := by
            rw [show 13 * u + 21 + s = (11 * u + 20 + s) + (2 * u) + 1 by ring, pow_add, pow_add, pow_succ]; ring
        _ = 128 * 2 ^ (13 * u + 14 + s) := by
            rw [show 13 * u + 21 + s = (13 * u + 14 + s) + 7 by ring, pow_add]; ring
    have cJ2 : Fintype.card (Fin j) * 2 ^ rg' * 1 = 64 * M' := by
      rw [Fintype.card_fin, hj, hrg', hM']
      calc 2 ^ (11 * u + 20 + s) * 2 ^ (2 * u) * 1 = 2 ^ (13 * u + 20 + s) := by
            rw [hpow, mul_one]; congr 1; ring
        _ = 64 * 2 ^ (13 * u + 14 + s) := by
            rw [show 13 * u + 20 + s = (13 * u + 14 + s) + 6 by ring, pow_add]; ring
    have cι : Fintype.card (κ × (Fin rg → ZMod 2) × Fin P) = M' := hcardι
    have cI : Fintype.card (Fin (64 * (b + c0))) = 64 * L := by
      rw [Fintype.card_fin, hbc]
    have hLM : L ≤ M' := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hK : T * B ≤ 2 ^ (7 * u + 14) := by
      calc T * B ≤ 2 ^ (4 * u + 4) * 2 ^ (3 * u + 10) := Nat.mul_le_mul hTle (le_of_eq hB)
        _ = 2 ^ (7 * u + 14) := by rw [hpow]; congr 1; ring
    have hper : cD + Fintype.card (Fin (64 * (b + c0))) + cE +
        (Fintype.card κ * (2 * 2 ^ rg) + Fintype.card κ * 2 ^ rg * P) ≤ 2 ^ 24 * M' := by
      rw [cI, cM]
      have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
      have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      rw [h24]
      rw [h21] at hcD hcE
      omega
    have hrest : Fintype.card (Fin j) * (2 * 2 ^ rg') + Fintype.card (Fin j) * 2 ^ rg' * 1 + cF ≤
        2 ^ 23 * M' := by
      rw [cJ1, cJ2]
      have h21 : (2 : ℕ) ^ 21 = 2097152 := by norm_num
      rw [h21] at hcF
      have h23 : (2 : ℕ) ^ 23 = 8388608 := by norm_num
      rw [h23]
      omega
    clear_value T
    have hT1 := Nat.mul_le_mul hK hper
    have hT2 : (T * B - 1) * (Fintype.card κ * 2 ^ rg * P) ≤ 2 ^ (7 * u + 14) * M' := by
      rw [cM]; exact Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) hK)
    have h23le : 2 ^ 23 ≤ 2 ^ (7 * u + 14) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1le : 1 ≤ 2 ^ (7 * u + 14) := Nat.one_le_two_pow
    have hfin : 2 ^ (7 * u + 14) * (2 ^ 24 * M') + 2 ^ (7 * u + 14) * M' + 2 ^ 23 * M' + M' ≤
        2 ^ (7 * u + 50) * M' := by
      have e : 2 ^ (7 * u + 50) = 2 ^ (7 * u + 14) * 2 ^ 36 := by
        rw [← pow_add]
      have hm1 : 2 ^ 23 * M' ≤ 2 ^ (7 * u + 14) * M' := Nat.mul_le_mul_right _ h23le
      have hm2 : M' ≤ 2 ^ (7 * u + 14) * M' := Nat.le_mul_of_pos_left _ h1le
      rw [e]
      generalize 2 ^ (7 * u + 14) = K at *
      have h36 : (2 : ℕ) ^ 36 = 68719476736 := by norm_num
      have h24 : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      rw [h36, h24]
      nlinarith [Nat.zero_le (K * M')]
    rw [cι]
    linarith [hT1, hT2, hrest, hfin]

/-- `lemma9_inst` with the number of column bits as a free variable `μ`. -/
theorem lemma9_inst' (u s μ R : ℕ) (hu : 40 ≤ u) (hs : u + 26 ≤ s) (hμ : μ = 13 * u + 14 + s)
    (hR : R ≤ 2 ^ μ) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (_ : DecidableEq Ξ) (_ : Inhabited Ξ) (p t N : ℕ)
      (eN : (Fin μ → Bool) ≃ Fin N)
      (enc : Ξ → Fin p → ZMod 2)
      (Am : Ξ → (Fin t → ZMod 2) →ₗ[ZMod 2] ((Fin μ → Bool) → ZMod 2))
      (Pm : (Fin (p + t) → ZMod 2) → (Fin N → ZMod 2)) (c : ℕ),
      N = 2 ^ μ ∧ p + t ≤ R + 2 ^ (12 * u + 15 + s) ∧
      CondenserProp Am R ((1 / 2 : ℝ) ^ (2 ^ s)) ∧
      (∀ ξ y, Pm (Fin.append (enc ξ) y) = fun i => Am ξ y (eN.symm i)) ∧
      StoreCost Pm c ∧ c ≤ 2 ^ (7 * u + 50) * 2 ^ μ := by
  subst hμ
  obtain ⟨Ξ, i1, i2, i3, p, t, N, eN, enc, Am, Pm, c, h1, h2, h3, h4, h5⟩ :=
    lemma9_inst u s R hu hs hR
  refine ⟨Ξ, i1, i2, i3, p, t, N, eN, enc, Am, Pm, c, ?_, h1, h2, h3, h4, h5⟩
  have := Fintype.card_congr eN
  simpa using this.symm

end DenseMcsp
