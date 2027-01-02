/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Finset.Max
import SuperlinearMcsp.GlobalPrice

/-!
# Split each shifted wire list into diagonal and paired bundles
-/

open scoped BigOperators
open Classical

namespace SuperlinearMcsp.GlobalDecompose

noncomputable section

abbrev Cross (A : Type*) (d : ℕ) := ((A × Fin d) × Fin d) × Fin (Energy.mStar d)
abbrev Diagonal (A : Type*) (d : ℕ) := (A × Fin d) × Fin (Energy.mStar d)
abbrev PairRef (d : ℕ) := {ij : Fin d × Fin d // ij.1 < ij.2}
abbrev PairKey (A : Type*) (d : ℕ) := A × PairRef d
abbrev PairSlots (A : Type*) (d : ℕ) := PairKey A d × (Fin 2 × Fin (Energy.mStar d))

def crossToSeparated {A : Type*} (d : ℕ) : Cross A d → Diagonal A d ⊕ PairSlots A d :=
  fun x =>
    let a := x.1.1.1
    let i := x.1.1.2
    let j := x.1.2
    let r := x.2
    if h : i = j then
      Sum.inl ((a, i), r)
    else if h : i < j then
      Sum.inr ((a, ⟨(i, j), h⟩), (0, r))
    else
      let hji : j < i := by omega
      Sum.inr ((a, ⟨(j, i), hji⟩), (1, r))

def separatedToCross {A : Type*} (d : ℕ) : Diagonal A d ⊕ PairSlots A d → Cross A d
  | Sum.inl ((a, i), r) => (((a, i), i), r)
  | Sum.inr ((a, ij), (side, r)) =>
      if side = 0 then (((a, ij.1.1), ij.1.2), r)
      else (((a, ij.1.2), ij.1.1), r)

theorem separatedToCross_crossToSeparated {A : Type*} (d : ℕ) (x : Cross A d) :
    separatedToCross d (crossToSeparated d x) = x := by
  rcases x with ⟨⟨⟨a, i⟩, j⟩, r⟩
  by_cases hEq : i = j
  · simp [crossToSeparated, separatedToCross, hEq]
  · by_cases hLt : i < j
    · simp [crossToSeparated, separatedToCross, hEq, hLt]
    · have hji : j < i := by omega
      simp [crossToSeparated, separatedToCross, hEq, hLt]

theorem crossToSeparated_separatedToCross {A : Type*} (d : ℕ)
    (x : Diagonal A d ⊕ PairSlots A d) : crossToSeparated d (separatedToCross d x) = x := by
  cases x with
  | inl z =>
    rcases z with ⟨⟨a, i⟩, r⟩
    simp [crossToSeparated, separatedToCross]
  | inr z =>
    rcases z with ⟨key, sideRest⟩
    rcases key with ⟨a, ij⟩
    rcases ij with ⟨⟨i, j⟩, hij⟩
    change i < j at hij
    rcases sideRest with ⟨side, r⟩
    fin_cases side
    · have hne : ¬ i = j := by omega
      simp [crossToSeparated, separatedToCross, hne, hij]
    · have hji : ¬ j < i := by omega
      have hne : ¬ j = i := by omega
      simp [crossToSeparated, separatedToCross, hji, hne]

def crossEquiv {A : Type*} (d : ℕ) : Cross A d ≃ Diagonal A d ⊕ PairSlots A d :=
  Equiv.ofBijective (crossToSeparated d) ⟨
    (fun x y h => by
      calc
        x = separatedToCross d (crossToSeparated d x) := (separatedToCross_crossToSeparated d x).symm
        _ = separatedToCross d (crossToSeparated d y) := congrArg (separatedToCross d) h
        _ = y := separatedToCross_crossToSeparated d y),
    (fun y => ⟨separatedToCross d y, crossToSeparated_separatedToCross d y⟩)⟩

@[simp] theorem crossEquiv_symm_apply {A : Type*} (d : ℕ)
    (z : Diagonal A d ⊕ PairSlots A d) : (crossEquiv d).symm z = separatedToCross d z := by
  apply (crossEquiv d).injective
  rw [(crossEquiv d).apply_symm_apply]
  change z = crossToSeparated d (separatedToCross d z)
  exact (crossToSeparated_separatedToCross d z).symm

abbrev Separated (M A : Type*) (d : ℕ) := M ⊕ (Diagonal A d ⊕ PairSlots A d)

def splitWireEquiv {E M A : Type*} (d : ℕ) (wire : E ≃ M ⊕ Cross A d) :
    E ≃ Separated M A d :=
  wire.trans (Equiv.sumCongr (Equiv.refl M) (crossEquiv d))

def isCross {E M A S : Type*} (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d)
    (s : S) (e : E) : Bool :=
  match wire s e with
  | Sum.inl _ => false
  | Sum.inr _ => true

def monoWidth {E M A : Type*} (d : ℕ) (wire : E ≃ M ⊕ Cross A d)
    (width : E → ℕ) (m : M) : ℕ := width ((splitWireEquiv d wire).symm (Sum.inl m))

def diagonalWidth {E M A : Type*} (d : ℕ) (wire : E ≃ M ⊕ Cross A d)
    (width : E → ℕ) (z : Diagonal A d) : ℕ :=
  width ((splitWireEquiv d wire).symm (Sum.inr (Sum.inl z)))

def pairSlotWidth {E M A : Type*} (d : ℕ) (wire : E ≃ M ⊕ Cross A d)
    (width : E → ℕ) (k : PairKey A d) (side : Fin 2)
    (r : Fin (Energy.mStar d)) : ℕ :=
  width ((splitWireEquiv d wire).symm (Sum.inr (Sum.inr (k, (side, r)))))

def leftWidth {E M A : Type*} (d : ℕ) (wire : E ≃ M ⊕ Cross A d)
    (width : E → ℕ) (k : PairKey A d) (r : Fin (Energy.mStar d)) : ℕ :=
  pairSlotWidth d wire width k 0 r

def rightWidth {E M A : Type*} (d : ℕ) (wire : E ≃ M ⊕ Cross A d)
    (width : E → ℕ) (k : PairKey A d) (r : Fin (Energy.mStar d)) : ℕ :=
  pairSlotWidth d wire width k 1 r

def crossFloorScore {E M A S : Type*} [Fintype E] (d : ℕ)
    (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ) (s : S) : ℝ :=
  by
    classical
    exact ∑ e, if isCross d wire s e = true then Energy.roundedPower (width e) else 0

def crossActualScore {E M A S : Type*} [Fintype E] (d : ℕ)
    (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ) (s : S) : ℝ :=
  ∑ e, if isCross d wire s e = true then GlobalPrice.slotPower (width e) else 0

noncomputable def maximizingShift {E M A S : Type*} [Fintype E] [Fintype S] [Nonempty S]
    (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ) : S :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset S)
    (crossFloorScore d wire width) Finset.univ_nonempty)

theorem maximizingShift_mem {E M A S : Type*} [Fintype E] [Fintype S] [Nonempty S]
    (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ) :
    ∀ s, crossFloorScore d wire width s ≤
      crossFloorScore d wire width (maximizingShift d wire width) := by
  intro s
  exact (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset S)
    (crossFloorScore d wire width) Finset.univ_nonempty)).2 s (Finset.mem_univ _)

theorem crossFloorScore_le_actual {E M A S : Type*} [Fintype E]
    (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ) (s : S) :
    crossFloorScore d wire width s ≤ crossActualScore d wire width s := by
  unfold crossFloorScore crossActualScore
  apply Finset.sum_le_sum
  intro e he
  by_cases h : isCross d wire s e = true
  · simp [h]
    exact (Energy.roundedPower_bounds (width e)).2
  · simp [h]

theorem cross_actual_le_floor_add {E M A S : Type*} [Fintype E]
    (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ) (s : S) :
    crossActualScore d wire width s ≤ crossFloorScore d wire width s + Fintype.card E := by
  unfold crossFloorScore crossActualScore
  calc
    (∑ e, if isCross d wire s e = true then GlobalPrice.slotPower (width e) else 0) ≤
        ∑ e, ((if isCross d wire s e = true then Energy.roundedPower (width e) else 0) + 1) := by
      apply Finset.sum_le_sum
      intro e he
      by_cases h : isCross d wire s e = true
      · simp [h]
        have hp := (Energy.roundedPower_bounds (width e)).1
        dsimp [GlobalPrice.slotPower]
        linarith
      · simp [h]
    _ = crossFloorScore d wire width s + Fintype.card E := by
      rw [Finset.sum_add_distrib]
      simp [crossFloorScore]

theorem maximizingShift_balanced {E M A S : Type*} [Fintype E] [Fintype S]
    [Nonempty S] (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ)
    (hHalf : ∀ e, 2 * (Finset.univ.filter (fun s : S => isCross d wire s e = true)).card =
      Fintype.card S) :
    (∑ e, GlobalPrice.slotPower (width e)) / 2 - (3 / 2 : ℝ) * Fintype.card E ≤
      crossActualScore d wire width (maximizingShift d wire width) := by
  obtain ⟨s₀, hs₀⟩ := Energy.exists_shift_balanced_bichromatic_cost
    (isCross d wire)
    (fun e => GlobalPrice.slotPower (width e))
    (fun e => Energy.roundedPower (width e)) hHalf
    (by intro e; exact (Energy.roundedPower_bounds (width e)).1)
    (by intro e; exact (Energy.roundedPower_bounds (width e)).2)
  have hmax := maximizingShift_mem d wire width s₀
  have hfloor := cross_actual_le_floor_add d wire width s₀
  have hmaxactual := crossFloorScore_le_actual d wire width (maximizingShift d wire width)
  have htotalround :
      (∑ e, GlobalPrice.slotPower (width e)) ≤
        (∑ e, Energy.roundedPower (width e)) + Fintype.card E := by
    calc
      (∑ e, GlobalPrice.slotPower (width e)) ≤
          ∑ e, (Energy.roundedPower (width e) + 1) := by
        apply Finset.sum_le_sum
        intro e he
        have hp := (Energy.roundedPower_bounds (width e)).1
        dsimp [GlobalPrice.slotPower]
        linarith
      _ = (∑ e, Energy.roundedPower (width e)) + Fintype.card E := by
        rw [Finset.sum_add_distrib]
        simp
  have hs₀floor : (∑ e, GlobalPrice.slotPower (width e)) / 2 -
      (3 / 2 : ℝ) * Fintype.card E ≤ crossFloorScore d wire width s₀ := by
    have h : (∑ e, GlobalPrice.slotPower (width e)) / 2 -
        (Fintype.card E : ℝ) / 2 ≤ crossActualScore d wire width s₀ := by
      simpa [crossActualScore, GlobalPrice.slotPower] using hs₀
    have hcross : crossActualScore d wire width s₀ ≤ crossFloorScore d wire width s₀ +
        Fintype.card E := hfloor
    nlinarith [h, hcross]
  have hscore : crossFloorScore d wire width s₀ ≤
      crossFloorScore d wire width (maximizingShift d wire width) := hmax
  have hcrossMax := hmaxactual
  linarith [hs₀floor, hscore, hcrossMax]

def monoData {E M A S : Type*} (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d)
    (width : E → ℕ) : S → M → ℕ := fun s m => monoWidth d (wire s) width m

def diagonalData {E M A S : Type*} (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d)
    (width : E → ℕ) : S → Diagonal A d → ℕ := fun s z => diagonalWidth d (wire s) width z

def leftData {E M A S : Type*} (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d)
    (width : E → ℕ) : S → PairKey A d → Fin (Energy.mStar d) → ℕ :=
  fun s k r => leftWidth d (wire s) width k r

def rightData {E M A S : Type*} (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d)
    (width : E → ℕ) : S → PairKey A d → Fin (Energy.mStar d) → ℕ :=
  fun s k r => rightWidth d (wire s) width k r

def shiftedCrossCost {E M A : Type*} [Fintype E] (d : ℕ)
    (wire : E ≃ M ⊕ Cross A d) (width : E → ℕ) : ℝ :=
  ∑ e, if (match wire e with | Sum.inl _ => false | Sum.inr _ => true) then
    GlobalPrice.slotPower (width e) else 0

theorem decomposition_total {S E M A : Type*} [Fintype S] [Fintype E] [Fintype M]
    [Fintype A] (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ) (s : S) :
    GlobalPrice.monoCost (monoData d wire width s) +
        GlobalPrice.diagonalCost (diagonalData d wire width s) +
        GlobalPrice.pairOldTotal d (leftData d wire width s) (rightData d wire width s) =
      ∑ e, GlobalPrice.slotPower (width e) := by
  let e := splitWireEquiv d (wire s)
  let sw (x : Separated M A d) := GlobalPrice.slotPower (width (e.symm x))
  have hr : (∑ x : E, GlobalPrice.slotPower (width x)) = ∑ x : Separated M A d, sw x := by
    simpa [e, sw] using (Equiv.sum_comp e sw)
  rw [hr]
  unfold GlobalPrice.monoCost GlobalPrice.diagonalCost GlobalPrice.pairOldTotal
    monoData diagonalData leftData rightData
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [sw, e, splitWireEquiv, GlobalPrice.pairOldCost, monoWidth, diagonalWidth,
    pairSlotWidth, leftWidth, rightWidth, crossEquiv_symm_apply, separatedToCross,
    GlobalPrice.slotPower]
  ring

theorem decomposition_cross {S E M A : Type*} [Fintype S] [Fintype E] [Fintype M]
    [Fintype A] (d : ℕ) (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ) (s : S) :
    GlobalPrice.diagonalCost (diagonalData d wire width s) +
        GlobalPrice.pairOldTotal d (leftData d wire width s) (rightData d wire width s) =
      ∑ e, if isCross d wire s e = true then GlobalPrice.slotPower (width e) else 0 := by
  classical
  have hAll := decomposition_total d wire width s
  have hClass : GlobalPrice.monoCost (monoData d wire width s) +
      (∑ e, if isCross d wire s e = true then GlobalPrice.slotPower (width e) else 0) =
        ∑ e, GlobalPrice.slotPower (width e) := by
    let e := wire s
    let f (z : M ⊕ Cross A d) := GlobalPrice.slotPower (width (e.symm z))
    have hr : (∑ x : E, GlobalPrice.slotPower (width x)) = ∑ z : M ⊕ Cross A d, f z := by
      simpa [e, f] using (Equiv.sum_comp e f)
    have hsplit : (∑ x : E, GlobalPrice.slotPower (width x)) =
        (∑ m : M, f (Sum.inl m)) + ∑ c : Cross A d, f (Sum.inr c) := by
      rw [hr, Fintype.sum_sum_type]
    have hmono : GlobalPrice.monoCost (monoData d wire width s) =
        ∑ m : M, f (Sum.inl m) := by
      simp [GlobalPrice.monoCost, monoData, monoWidth, splitWireEquiv, e, f,
        GlobalPrice.slotPower]
    let g (z : M ⊕ Cross A d) :=
      if isCross d wire s (e.symm z) = true then f z else 0
    have hcross : (∑ x : E,
        if isCross d wire s x = true then GlobalPrice.slotPower (width x) else 0) =
        ∑ c : Cross A d, f (Sum.inr c) := by
      have h := Equiv.sum_comp e g
      calc
        (∑ x : E, if isCross d wire s x = true then GlobalPrice.slotPower (width x) else 0) =
            ∑ x : E, g (e x) := by
              apply Finset.sum_congr rfl
              intro x hx
              dsimp only [g, f]
              rw [Equiv.symm_apply_apply]
        _ = ∑ z : M ⊕ Cross A d, g z := h
        _ = ∑ c : Cross A d, f (Sum.inr c) := by
          simp [g, isCross, f, e, Fintype.sum_sum_type]
    rw [hmono, hcross, hsplit]
  linarith [hAll, hClass]

def diagonalEmbed {A : Type*} (d : ℕ) : Diagonal A d → Cross A d
  | ((a, i), r) => (((a, i), i), r)

theorem diagonalEmbed_injective {A : Type*} (d : ℕ) :
    Function.Injective (diagonalEmbed (A := A) d) := by
  intro x y h
  rcases x with ⟨⟨a, i⟩, r⟩
  rcases y with ⟨⟨b, j⟩, q⟩
  simp [diagonalEmbed] at h
  rcases h with ⟨hab, hr⟩
  rcases hab with ⟨rfl, rfl⟩
  subst q
  rfl

def pairRep {A : Type*} {d : ℕ} (r : Fin (Energy.mStar d)) : PairKey A d → Cross A d
  | (a, ij) => (((a, ij.1.1), ij.1.2), r)

theorem pairRep_injective {A : Type*} {d : ℕ} (r : Fin (Energy.mStar d)) :
    Function.Injective (pairRep (A := A) r) := by
  intro x y h
  rcases x with ⟨a, ⟨ij, hij⟩⟩
  rcases y with ⟨b, ⟨jk, hjk⟩⟩
  have hab : a = b := by
    have := congrArg (fun z : Cross A d => z.1.1.1) h
    simpa [pairRep] using this
  have hp : ij = jk := by
    have := congrArg (fun z : Cross A d => (z.1.1.2, z.1.2)) h
    simpa [pairRep] using this
  apply Prod.ext
  · exact hab
  · apply Subtype.ext
    exact hp

theorem component_card_bounds {E M A : Type*} [Fintype E] [Fintype M] [Fintype A]
    (d : ℕ) (wire : E ≃ M ⊕ Cross A d) (hd : 0 < d) :
    Fintype.card M ≤ Fintype.card E ∧
      Fintype.card (Diagonal A d) ≤ Fintype.card E ∧
      Fintype.card (PairKey A d) ≤ Fintype.card E := by
  classical
  have hsum : Fintype.card E = Fintype.card M + Fintype.card (Cross A d) := by
    calc
      Fintype.card E = Fintype.card (M ⊕ Cross A d) := Fintype.card_congr wire
      _ = Fintype.card M + Fintype.card (Cross A d) := by simp
  have hm : Fintype.card M ≤ Fintype.card E := by omega
  have hcr : Fintype.card (Cross A d) ≤ Fintype.card E := by omega
  have hD : Fintype.card (Diagonal A d) ≤ Fintype.card (Cross A d) :=
    Fintype.card_le_of_injective (diagonalEmbed d) (diagonalEmbed_injective d)
  have hr : 0 < Energy.mStar d := by
    unfold Energy.mStar
    positivity
  let r : Fin (Energy.mStar d) := ⟨0, hr⟩
  have hK : Fintype.card (PairKey A d) ≤ Fintype.card (Cross A d) :=
    Fintype.card_le_of_injective (pairRep r) (pairRep_injective r)
  exact ⟨hm, hD.trans hcr, hK.trans hcr⟩

theorem placement_rounding_error_le {E M A : Type*} [Fintype E] [Fintype M] [Fintype A]
    (d : ℕ) (wire : E ≃ M ⊕ Cross A d) (hd : 0 < d) :
    GlobalPrice.placementRoundingError (K := PairKey A d) (M := M)
        (D := Diagonal A d) d ≤
      (Fintype.card E : ℝ) * (2 + 2 * (Energy.mStar d : ℝ)) := by
  obtain ⟨hm, hD, hK⟩ := component_card_bounds d wire hd
  have hm' : (Fintype.card M : ℝ) ≤ (Fintype.card E : ℝ) := by exact_mod_cast hm
  have hD' : (Fintype.card (Diagonal A d) : ℝ) ≤ (Fintype.card E : ℝ) := by
    exact_mod_cast hD
  have hK' : (Fintype.card (PairKey A d) : ℝ) ≤ (Fintype.card E : ℝ) := by
    exact_mod_cast hK
  have hmul := mul_le_mul_of_nonneg_right hK' (by positivity : 0 ≤ 2 * (Energy.mStar d : ℝ))
  unfold GlobalPrice.placementRoundingError
  nlinarith [hm', hD', hmul]

/-! The selected shift depends only on the old widths.  The high/low flags
enter only after it has been selected, so it works for every flag assignment. -/
set_option maxHeartbeats 2000000 in
theorem maximizing_shift_global_placement_contraction
    {S E M A : Type*} [Fintype S] [Nonempty S] [Fintype E] [Fintype M] [Fintype A]
    (d v : ℕ) (wire : S → E ≃ M ⊕ Cross A d) (width : E → ℕ)
    (hHalf : ∀ e, 2 * (Finset.univ.filter
      (fun s : S => isCross d wire s e = true)).card = Fintype.card S)
    (high : S → PairKey A d → Bool) (hd : 4 ≤ d) (heven : 2 ∣ d)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    let s := maximizingShift d wire width
    GlobalPrice.chosenActualTotal (high s) d v (monoData d wire width s)
      (diagonalData d wire width s) (leftData d wire width s) (rightData d wire width s) ≤
      Price.rho * (GlobalPrice.monoCost (monoData d wire width s) +
        GlobalPrice.diagonalCost (diagonalData d wire width s) +
        GlobalPrice.pairOldTotal d (leftData d wire width s) (rightData d wire width s)) +
      (3 / 2 : ℝ) * Fintype.card E +
      (Fintype.card (PairKey A d) : ℝ) *
        (Energy.bundleScale d * (2 : ℝ) ^ 60 + 2 * (Energy.mStar d : ℝ)) +
      GlobalPrice.placementRoundingError (K := PairKey A d) (M := M)
        (D := Diagonal A d) d := by
  dsimp only
  let s := maximizingShift d wire width
  have hTotal := decomposition_total d wire width s
  have hCross := decomposition_cross d wire width s
  have hMax := maximizingShift_balanced d wire width hHalf
  have hMax' :
      (∑ e, GlobalPrice.slotPower (width e)) / 2 -
        (3 / 2 : ℝ) * Fintype.card E ≤
      ∑ e, if isCross d wire s e = true then GlobalPrice.slotPower (width e) else 0 := by
    simpa [crossActualScore, s] using hMax
  have hBalanced :
      (GlobalPrice.monoCost (monoData d wire width s) +
        GlobalPrice.diagonalCost (diagonalData d wire width s) +
        GlobalPrice.pairOldTotal d (leftData d wire width s) (rightData d wire width s)) / 2 ≤
      GlobalPrice.diagonalCost (diagonalData d wire width s) +
        GlobalPrice.pairOldTotal d (leftData d wire width s) (rightData d wire width s) +
          (3 / 2 : ℝ) * Fintype.card E := by
    rw [hTotal, hCross]
    linarith [hMax']
  exact GlobalPrice.global_placement_contraction (high s) d v
    (monoData d wire width s) (diagonalData d wire width s)
    (leftData d wire width s) (rightData d wire width s)
    hd heven hv hv' ((3 / 2 : ℝ) * Fintype.card E) (by positivity) hBalanced

end

end SuperlinearMcsp.GlobalDecompose
