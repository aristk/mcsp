/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import SuperlinearMcsp.Price
import SuperlinearMcsp.SignedPacking

/-!
# Finite energy bookkeeping

The pair price from `Price` combines the two placements by averaging. Selecting
the cheaper placement preserves the represented term and costs at most this
average. A balanced bichromatic part then yields the one-step contraction.
-/

open scoped BigOperators

namespace SuperlinearMcsp.Energy

noncomputable section

/-- Number of positions in one old-direction bundle family. -/
def mStar (d : Nat) : Nat := 2 * d ^ 2

/-- Number of ends per group after one compression step. -/
def groupFactor (d : Nat) : Nat := 4 * mStar d * d

/-- The next degree in the four-power grouping construction. -/
def nextDegree (d : Nat) : Nat := groupFactor d * d

theorem groupFactor_eq (d : Nat) : groupFactor d = 8 * d ^ 3 := by
  simp [groupFactor, mStar]
  ring

theorem nextDegree_eq (d : Nat) : nextDegree d = 8 * d ^ 4 := by
  change groupFactor d * d = 8 * d ^ 4
  rw [groupFactor_eq]
  calc
    8 * d ^ 3 * d = 8 * (d ^ 3 * d) := by ring
    _ = 8 * d ^ 4 := by rw [← pow_succ d 3]

theorem grouped_degree_eq (d : Nat) :
    groupFactor d * d = 8 * d ^ 4 := by
  rw [groupFactor_eq]
  calc
    8 * d ^ 3 * d = 8 * (d ^ 3 * d) := by ring
    _ = 8 * d ^ 4 := by rw [← pow_succ d 3]

/-- Stay cost in the high-positive row. -/
def phiStayCost (a b v : Nat) : ℝ :=
  let t : ℝ := (min a b / v : Nat)
  (4 / 3 : ℝ) ^ Price.delta *
      ((a - 24 * t) ^ Price.beta + (b - t) ^ Price.beta) +
    (2 : ℝ) ^ Price.delta * (24 * t) ^ Price.beta

/-- Move cost in the high-positive row. -/
def phiMoveCost (a b : Nat) : ℝ :=
  (1 / 2 : ℝ) ^ Price.delta * (a + b : ℝ) ^ Price.beta

/-- Stay cost in the low-positive row. -/
def psiStayCost (a b : Nat) : ℝ :=
  (4 / 3 : ℝ) ^ Price.delta * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) +
    (2 : ℝ) ^ Price.delta * (0 : ℝ) ^ Price.beta

/-- Move cost in the low-positive row. -/
def psiMoveCost (a b v : Nat) : ℝ :=
  let t : ℝ := (min a b / v : Nat)
  (1 / 2 : ℝ) ^ Price.delta * (a + b - t) ^ Price.beta

/-- The two-placement averages used in `Price.two_rows`. -/
def phiAverage (a b v : Nat) : ℝ :=
  (phiStayCost a b v + phiMoveCost a b) / 2

def psiAverage (a b v : Nat) : ℝ :=
  (psiStayCost a b + psiMoveCost a b v) / 2

def selectedPhiCost (a b v : Nat) : ℝ := min (phiStayCost a b v) (phiMoveCost a b)

def selectedPsiCost (a b v : Nat) : ℝ := min (psiStayCost a b) (psiMoveCost a b v)

/-- The two row averages obey the explicit per-bundle price bound. -/
theorem block_price_bounds (a b v : Nat) (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    phiAverage a b v ≤ Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) +
        (2 : ℝ) ^ 60 ∧
      psiAverage a b v ≤ Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) +
        (2 : ℝ) ^ 60 := by
  have h := Price.two_rows a b v hv hv'
  constructor
  · simpa [phiAverage, phiStayCost, phiMoveCost, Price.cost, Price.beta, div_eq_mul_inv]
      using h.1
  · simpa [psiAverage, psiStayCost, psiMoveCost, Price.cost, Price.beta, div_eq_mul_inv]
      using h.2

/-- The cheaper of two placement costs is no larger than their mean. -/
theorem min_le_average (x y : ℝ) : min x y ≤ (x + y) / 2 := by
  rcases le_total x y with h | h <;> simp [min_eq_left h, min_eq_right h] <;> linarith

/-- Finite pairing, diagonal, and monochromatic costs contract after a balanced
bichromatic split. `err` accounts for the floor loss in the color balance and
the slot rounding; `overhead` is the additive bound for one paired bundle.
-/
theorem finite_balanced_contraction {K : Type*} [Fintype K]
    (mono diagonal : ℝ) (paired pairAverage : K → ℝ)
    (diagonalAverage err overhead : ℝ)
    (hDiagonal : 0 ≤ diagonal) (herr : 0 ≤ err)
    (hDiagonalAverage : diagonalAverage ≤ diagonal / 2)
    (hPairAverage : ∀ k, pairAverage k ≤ Price.xi * paired k + overhead)
    (hBalanced : (mono + diagonal + ∑ k, paired k) / 2 ≤
      diagonal + ∑ k, paired k + err) :
    mono + diagonalAverage + ∑ k, pairAverage k ≤
      Price.rho * (mono + diagonal + ∑ k, paired k) + err +
        (Fintype.card K : ℝ) * overhead := by
  have hParams := Price.parameters
  have hXiHalf : (1 / 2 : ℝ) ≤ Price.xi := hParams.2.2.1
  have hXiLe : Price.xi ≤ 1 := hParams.2.2.2.1.le
  have hXiNonneg : 0 ≤ Price.xi := le_trans (by norm_num) hXiHalf
  have hRho : Price.rho = (1 + Price.xi) / 2 := rfl
  have hDiagPrice : diagonalAverage ≤ Price.xi * diagonal := by
    calc
      diagonalAverage ≤ diagonal / 2 := hDiagonalAverage
      _ ≤ Price.xi * diagonal := by nlinarith
  have hPairSum : (∑ k, pairAverage k) ≤
      Price.xi * (∑ k, paired k) + (Fintype.card K : ℝ) * overhead := by
    calc
      (∑ k, pairAverage k) ≤ ∑ k, (Price.xi * paired k + overhead) :=
        Finset.sum_le_sum fun k hk ↦ hPairAverage k
      _ = Price.xi * (∑ k, paired k) + (Fintype.card K : ℝ) * overhead := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hCross : mono ≤ diagonal + ∑ k, paired k + 2 * err := by
    linarith [hBalanced]
  have hContract : mono + Price.xi * (diagonal + ∑ k, paired k) ≤
      Price.rho * (mono + diagonal + ∑ k, paired k) + err := by
    have hScale := mul_le_mul_of_nonneg_left hCross (by linarith : 0 ≤ (1 - Price.xi) / 2)
    rw [hRho]
    nlinarith [hScale]
  calc
    mono + diagonalAverage + ∑ k, pairAverage k ≤
        mono + Price.xi * diagonal +
          (Price.xi * (∑ k, paired k) + (Fintype.card K : ℝ) * overhead) := by
      exact add_le_add (add_le_add_right hDiagPrice mono) hPairSum
    _ = mono + Price.xi * (diagonal + ∑ k, paired k) +
          (Fintype.card K : ℝ) * overhead := by ring
    _ ≤ Price.rho * (mono + diagonal + ∑ k, paired k) + err +
          (Fintype.card K : ℝ) * overhead := by linarith [hContract]

/-- A rounded power cost is within one unit below its real value. -/
def roundedPower (w : Nat) : ℝ := (⌊(w : ℝ) ^ Price.beta⌋₊ : ℝ)

theorem roundedPower_bounds (w : Nat) :
    (w : ℝ) ^ Price.beta - 1 ≤ roundedPower w ∧
      roundedPower w ≤ (w : ℝ) ^ Price.beta := by
  constructor
  · have h := Nat.lt_floor_add_one ((w : ℝ) ^ Price.beta)
    dsimp [roundedPower]
    linarith
  · exact Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg w) _)

/-- Exact half-bichromatic incidence and integer-floor rounding produce a
shift carrying at least half the total real cost, up to one half per edge.
The error term is independent of how a witness shift is selected. -/
theorem exists_shift_balanced_bichromatic_cost {S E : Type*}
    [Fintype S] [Nonempty S] [Fintype E]
    (bichromatic : S → E → Bool)
    (cost rounded : E → ℝ)
    (hHalf : ∀ e, 2 * (Finset.univ.filter (fun s : S => bichromatic s e = true)).card =
      Fintype.card S)
    (hRoundedLower : ∀ e, cost e - 1 ≤ rounded e)
    (hRoundedUpper : ∀ e, rounded e ≤ cost e) :
    ∃ s, (∑ e, cost e) / 2 - (Fintype.card E : ℝ) / 2 ≤
      ∑ e, if bichromatic s e = true then cost e else 0 := by
  classical
  let roundedTotal : ℝ := ∑ e, rounded e
  let roundedOn (s : S) : ℝ := ∑ e, if bichromatic s e = true then rounded e else 0
  have hMean : (∑ s : S, roundedOn s) =
      (Fintype.card S : ℝ) * (roundedTotal / 2) := by
    calc
      (∑ s : S, roundedOn s) =
          ∑ e : E, ∑ s : S, if bichromatic s e = true then rounded e else 0 := by
        simp only [roundedOn]
        rw [Finset.sum_comm]
      _ = ∑ e : E, rounded e *
          (Finset.univ.filter (fun s : S => bichromatic s e)).card := by
        apply Finset.sum_congr rfl
        intro e he
        calc
          (∑ s : S, if bichromatic s e = true then rounded e else 0) =
              ∑ s : S, rounded e * (if bichromatic s e = true then 1 else 0) := by
            apply Finset.sum_congr rfl
            intro s hs
            by_cases h : bichromatic s e = true <;> simp [h]
          _ = rounded e * ∑ s : S, if bichromatic s e = true then 1 else 0 := by
            rw [← Finset.mul_sum]
          _ = rounded e * (Finset.univ.filter (fun s : S => bichromatic s e = true)).card := by
            have hCardSumNat :
                (Finset.univ.filter (fun s : S => bichromatic s e = true)).card =
                  ∑ s : S, if bichromatic s e = true then 1 else 0 :=
              Finset.card_filter (fun s : S => bichromatic s e = true)
                (Finset.univ : Finset S)
            have hCardSum :
                ((Finset.univ.filter (fun s : S => bichromatic s e = true)).card : ℝ) =
                  ∑ s : S, if bichromatic s e = true then (1 : ℝ) else 0 := by
              exact_mod_cast hCardSumNat
            exact congrArg (fun x : ℝ => rounded e * x) hCardSum.symm
      _ = (∑ e : E, rounded e) * ((Fintype.card S : ℝ) / 2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e he
        have hCount :
            ((Finset.univ.filter (fun s : S => bichromatic s e = true)).card : ℝ) =
              (Fintype.card S : ℝ) / 2 := by
          have hCast : (2 : ℝ) *
              ((Finset.univ.filter (fun s : S => bichromatic s e = true)).card : ℝ) =
                (Fintype.card S : ℝ) := by
            exact_mod_cast hHalf e
          linarith
        rw [hCount]
      _ = (Fintype.card S : ℝ) * (roundedTotal / 2) := by
        dsimp [roundedTotal]
        ring
  have hAverage : ∃ s, roundedTotal / 2 ≤ roundedOn s := by
    by_contra h
    have hStrict : ∀ s, roundedOn s < roundedTotal / 2 := by
      intro s
      by_contra hs
      exact h ⟨s, le_of_not_gt hs⟩
    let s₀ : S := Classical.choice ‹Nonempty S›
    have hlt : (∑ s : S, roundedOn s) < ∑ _s : S, roundedTotal / 2 :=
      Finset.sum_lt_sum
        (fun s hs => (hStrict s).le)
        ⟨s₀, Finset.mem_univ _, hStrict s₀⟩
    have hConst : (∑ _s : S, roundedTotal / 2) =
        (Fintype.card S : ℝ) * (roundedTotal / 2) := by simp
    rw [hMean, hConst] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨s, hs⟩ := hAverage
  have hRoundedTotal : (∑ e, cost e) ≤ roundedTotal + (Fintype.card E : ℝ) := by
    calc
      (∑ e, cost e) ≤ ∑ e, (rounded e + 1) :=
        Finset.sum_le_sum (fun e he => by linarith [hRoundedLower e])
      _ = roundedTotal + (Fintype.card E : ℝ) := by
        simp [roundedTotal, Finset.sum_add_distrib]
  have hHalfTotal : (∑ e, cost e) / 2 - (Fintype.card E : ℝ) / 2 ≤
      roundedTotal / 2 := by linarith
  have hActual (s : S) : roundedOn s ≤
      ∑ e, if bichromatic s e = true then cost e else 0 := by
    dsimp [roundedOn]
    apply Finset.sum_le_sum
    intro e he
    by_cases h : bichromatic s e = true <;> simp [h, hRoundedUpper e]
  exact ⟨s, hHalfTotal.trans (hs.trans (hActual s))⟩

/-- Apply the balance lemma to integer floors of the actual width powers. -/
theorem exists_shift_floor_power_balance {S E : Type*}
    [Fintype S] [Nonempty S] [Fintype E]
    (bichromatic : S → E → Bool) (width : E → Nat)
    (hHalf : ∀ e, 2 * (Finset.univ.filter (fun s : S => bichromatic s e = true)).card =
      Fintype.card S) :
    ∃ s, (∑ e, (width e : ℝ) ^ Price.beta) / 2 - (Fintype.card E : ℝ) / 2 ≤
      ∑ e, if bichromatic s e = true then (width e : ℝ) ^ Price.beta else 0 := by
  apply exists_shift_balanced_bichromatic_cost bichromatic
    (fun e => (width e : ℝ) ^ Price.beta)
    (fun e => roundedPower (width e)) hHalf
  · intro e
    exact (roundedPower_bounds (width e)).1
  · intro e
    exact (roundedPower_bounds (width e)).2

/-- Each selected paired-bundle term is charged at the block average from `Price`.
The equality of the two placement values is supplied by the exact selection
lemma in `SignedPacking.selectedPlacementSum_eq`. -/
theorem selected_phi_block_bound (a b v : Nat) (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    selectedPhiCost a b v ≤ Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) +
      (2 : ℝ) ^ 60 := by
  have hp := block_price_bounds a b v hv hv'
  exact (min_le_average _ _).trans hp.1

theorem selected_psi_block_bound (a b v : Nat) (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    selectedPsiCost a b v ≤ Price.xi * ((a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta) +
      (2 : ℝ) ^ 60 := by
  exact (min_le_average _ _).trans (block_price_bounds a b v hv hv').2

def selectedBlockCost (high : Bool) (a b v : Nat) : ℝ :=
  if high then selectedPhiCost a b v else selectedPsiCost a b v

def oldBlockCost (a b : Nat) : ℝ := (a : ℝ) ^ Price.beta + (b : ℝ) ^ Price.beta

theorem selected_block_cost_bound (high : Bool) (a b v : Nat)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) :
    selectedBlockCost high a b v ≤ Price.xi * oldBlockCost a b + (2 : ℝ) ^ 60 := by
  cases high <;> simp [selectedBlockCost, oldBlockCost,
    selected_phi_block_bound a b v hv hv', selected_psi_block_bound a b v hv hv']

/-- Common per-bundle normalization from `m_* = 2d^2`. -/
def bundleScale (d : Nat) : ℝ := (mStar d : ℝ) ^ (1 - Price.beta)

theorem bundleScale_nonneg (d : Nat) : 0 ≤ bundleScale d := by
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Finite sum of the actual selected block costs, including `m_*` scaling. -/
theorem finite_selected_pair_bound {K : Type*} [Fintype K] (d v : Nat)
    (hv : 24 ≤ v) (hv' : v ≤ 131072) (high : K → Bool)
    (a b : K → Nat) :
    (∑ k, bundleScale d * selectedBlockCost (high k) (a k) (b k) v) ≤
      Price.xi * (∑ k, bundleScale d * oldBlockCost (a k) (b k)) +
        (Fintype.card K : ℝ) * (bundleScale d * (2 : ℝ) ^ 60) := by
  calc
    (∑ k, bundleScale d * selectedBlockCost (high k) (a k) (b k) v) ≤
        ∑ k, (Price.xi * (bundleScale d * oldBlockCost (a k) (b k)) +
          bundleScale d * (2 : ℝ) ^ 60) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := selected_block_cost_bound (high k) (a k) (b k) v hv hv'
      have hs := bundleScale_nonneg d
      calc
        bundleScale d * selectedBlockCost (high k) (a k) (b k) v ≤
            bundleScale d * (Price.xi * oldBlockCost (a k) (b k) + (2 : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left h hs
        _ = Price.xi * (bundleScale d * oldBlockCost (a k) (b k)) +
            bundleScale d * (2 : ℝ) ^ 60 := by ring
    _ = Price.xi * (∑ k, bundleScale d * oldBlockCost (a k) (b k)) +
        (Fintype.card K : ℝ) * (bundleScale d * (2 : ℝ) ^ 60) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]

/-- §11.4 one-step contraction for the actual paired-bundle price. The balance
hypothesis includes color-floor losses in `err`; the finite term selection uses
one placement per term, as certified by `SignedPacking.selectedPlacementSum_eq`.
-/
theorem one_step_contraction_from_blocks {K : Type*} [Fintype K]
    (d v : Nat) (hv : 24 ≤ v) (hv' : v ≤ 131072) (high : K → Bool)
    (a b : K → Nat) (mono diagonal diagonalAverage err : ℝ)
    (hDiagonal : 0 ≤ diagonal) (herr : 0 ≤ err)
    (hDiagonalAverage : diagonalAverage ≤ diagonal / 2)
    (hBalanced : (mono + diagonal +
        ∑ k, bundleScale d * oldBlockCost (a k) (b k)) / 2 ≤
      diagonal + ∑ k, bundleScale d * oldBlockCost (a k) (b k) + err) :
    mono + diagonalAverage +
        ∑ k, bundleScale d * selectedBlockCost (high k) (a k) (b k) v ≤
      Price.rho * (mono + diagonal +
        ∑ k, bundleScale d * oldBlockCost (a k) (b k)) + err +
        (Fintype.card K : ℝ) * (bundleScale d * (2 : ℝ) ^ 60) := by
  apply finite_balanced_contraction mono diagonal
    (fun k ↦ bundleScale d * oldBlockCost (a k) (b k))
    (fun k ↦ bundleScale d * selectedBlockCost (high k) (a k) (b k) v)
    diagonalAverage err (bundleScale d * (2 : ℝ) ^ 60)
  · exact hDiagonal
  · exact herr
  · exact hDiagonalAverage
  · intro k
    have h := selected_block_cost_bound (high k) (a k) (b k) v hv hv'
    calc
      bundleScale d * selectedBlockCost (high k) (a k) (b k) v ≤
          bundleScale d * (Price.xi * oldBlockCost (a k) (b k) + (2 : ℝ) ^ 60) :=
        mul_le_mul_of_nonneg_left h (bundleScale_nonneg d)
      _ = Price.xi * (bundleScale d * oldBlockCost (a k) (b k)) +
          bundleScale d * (2 : ℝ) ^ 60 := by ring
  · exact hBalanced

/-- Geometric iteration for a one-step contraction with an additive cost. -/
theorem iterate_contraction (rho add : ℝ) (hrho0 : 0 ≤ rho) (energy : Nat → ℝ)
    (hstep : ∀ n, energy (n + 1) ≤ rho * energy n + add) :
    ∀ n, energy n ≤ rho ^ n * energy 0 +
      add * (∑ i ∈ Finset.range n, rho ^ i) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsumEq : rho * (∑ i ∈ Finset.range n, rho ^ i) + 1 =
        ∑ i ∈ Finset.range (n + 1), rho ^ i := by
      simp only [Finset.mul_sum, ← pow_succ', Finset.sum_range_succ', pow_zero]
    calc
      energy (n + 1) ≤ rho * energy n + add := hstep n
      _ ≤ rho * (rho ^ n * energy 0 + add *
          (∑ i ∈ Finset.range n, rho ^ i)) + add := by
        exact add_le_add (mul_le_mul_of_nonneg_left ih hrho0) le_rfl
      _ = rho ^ (n + 1) * energy 0 +
          add * (rho * (∑ i ∈ Finset.range n, rho ^ i) + 1) := by ring
      _ ≤ rho ^ (n + 1) * energy 0 +
          add * (∑ i ∈ Finset.range (n + 1), rho ^ i) := by
        rw [hsumEq]

/-- Degree and restoration constants appearing in the §11.5 refresh step. -/
def restorationFactor (d₀ : Nat) (k₀ : ℝ) : ℝ :=
  (d₀ : ℝ) ^ (Price.beta - 1) * (1 + 2 * k₀)

theorem restoration_factor_bound (d₀ : Nat) (k₀ B₀ : ℝ)
    (hd : (d₀ : ℝ) ≤ B₀) (hk : k₀ ≤ B₀) (hB : 1 ≤ B₀) :
    restorationFactor d₀ k₀ ≤ B₀ ^ (Price.beta - 1) * (1 + 2 * B₀) := by
  unfold restorationFactor
  have hbpow : 0 ≤ Price.beta - 1 := by
    have := Price.parameters
    linarith
  have hd0 : 0 ≤ (d₀ : ℝ) := Nat.cast_nonneg d₀
  have hpow0 : 0 ≤ (d₀ : ℝ) ^ (Price.beta - 1) := Real.rpow_nonneg hd0 _
  have hBpow0 : 0 ≤ B₀ ^ (Price.beta - 1) := Real.rpow_nonneg (by linarith) _
  by_cases hkfactor : 0 ≤ 1 + 2 * k₀
  · calc
      (d₀ : ℝ) ^ (Price.beta - 1) * (1 + 2 * k₀) ≤
          (d₀ : ℝ) ^ (Price.beta - 1) * (1 + 2 * B₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hpow0
      _ ≤ B₀ ^ (Price.beta - 1) * (1 + 2 * B₀) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hd0 (by linarith) hbpow) (by linarith)
  · have hleft : (d₀ : ℝ) ^ (Price.beta - 1) * (1 + 2 * k₀) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hpow0 (by linarith)
    have hright : 0 ≤ B₀ ^ (Price.beta - 1) * (1 + 2 * B₀) :=
      mul_nonneg hBpow0 (by linarith)
    linarith

end

end SuperlinearMcsp.Energy
