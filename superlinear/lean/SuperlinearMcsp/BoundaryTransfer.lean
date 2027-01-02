/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.SliceBounds
import SuperlinearMcsp.Filler

namespace SuperlinearMcsp.BoundaryTransfer

open SuperlinearMcsp.BoundaryScale SuperlinearMcsp.Filler SuperlinearMcsp.Tables
open Research.B2
open scoped Classical

set_option exponentiation.threshold 300
set_option maxRecDepth 4096

/-- Inputs accepted by a circuit on its full truth-table domain. -/
def acceptedInputs {N : ℕ} (R : Research.B2.Circuit N) : Finset (Filler.Bits N) :=
  Finset.univ.filter fun x ↦ R.eval x = true

/-- Rewire an outer circuit from one truth-table indexing convention to another. -/
def reindexOuter {n N : ℕ} (idx idx₀ : Fin N ≃ Filler.Bits n)
    (outer : Research.B2.Circuit N) : Research.B2.Circuit N :=
  outer.specialize fun i ↦ .input (idx.symm (idx₀ i))

theorem reindexOuter_eval {n N : ℕ} (idx idx₀ : Fin N ≃ Filler.Bits n)
    (outer : Research.B2.Circuit N) (x : Table n) :
    (reindexOuter idx idx₀ outer).eval (fun i ↦ x (idx i)) =
      outer.eval (fun i ↦ x (idx₀ i)) := by
  rw [reindexOuter, Research.B2.Circuit.eval_specialize]
  simp [Research.B2.Wire.eval]

theorem reindexOuter_solves {n N a b : ℕ} (idx idx₀ : Fin N ≃ Filler.Bits n)
    (outer : Research.B2.Circuit N)
    (houter : SolvesGap idx₀ outer a b) :
    SolvesGap idx (reindexOuter idx idx₀ outer) a b := by
  intro x
  constructor
  · intro hx
    rw [reindexOuter_eval]
    exact (houter x).1 hx
  · intro hx
    rw [reindexOuter_eval] at hx
    exact (houter x).2 hx

/-- The finite conditions required from the address-redirection upper
construction.  In particular, the cost allowance is the exact finite-bank
budget that appears in `ColumnUpper.at_floor`. -/
def InnerUpperAt (n K : ℕ) (c : ℝ) : Prop :=
  ∀ (h k w F : ℕ),
    k = 2 ^ h → h ≤ n → n ≤ w → n - h ≤ 5 * Nat.log2 n →
    k * w + F + k * w ≤ 2 ^ n →
    NearBoundary.usedBits k w F + (k : ℝ) * n +
      (K : ℝ) * Nat.log2 n * (2 : ℝ) ^ n / n ≤ c * (2 : ℝ) ^ n →
    ∃ idx : Fin (2 ^ n) ≃ Filler.Bits n,
      Filler.LowOnPermutations idx k w F ⌊c * (2 : ℝ) ^ n / n⌋₊

/-- The sparse-relation lower bound used after restricting the outer circuit. -/
def SparseRelationAt (d delta h k w : ℕ) : Prop :=
  ∀ (R : Research.B2.Circuit (k * w + k * w)),
    (∀ x, Filler.Permuted k w x → R.eval x = true) →
    (acceptedInputs R).card ≤ 2 ^ (k * w + (k * w) / 2 ^ 264) →
    delta * k * h * dyadicScale d h ≤ R.cost + k * w

set_option maxHeartbeats 1000000
/-- Conditional transfer from the finite filler argument to every outer index
convention.  The upper hypothesis is precisely the strengthened finite API
expected from `ColumnUpper.at_floor`; the sparse relation hypothesis is used
only on the circuit returned by `Filler.projection`. -/
theorem outer_lower_bound_eventually
    (K B d delta target : ℕ) (lam : ℝ)
    (hd : 0 < d) (hlam : 0 < lam) (hlammax : lam ≤ 1 / 32)
    (hlamexact : lam = 1 / (2 : ℝ) ^ 272)
    (hbudget : 32 + (K : ℝ) ≤ lam * (B : ℝ))
    (hTarget : 8 ≤ lam * delta * target) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ c m : ℝ,
      0 < m → m ≤ c → m ≤ 1 - c →
      (B : ℝ) * Nat.log2 n ≤ m * n →
      ∀ (idx₀ : Fin (2 ^ n) ≃ Filler.Bits n)
        (outer : Research.B2.Circuit (2 ^ n)),
        SolvesGap idx₀ outer ⌊c * (2 : ℝ) ^ n / n⌋₊
          ⌊(c + lam * m) * (2 : ℝ) ^ n / n⌋₊ →
        InnerUpperAt n K c →
        (∀ (h k w : ℕ), n / 2 + 1 ≤ h → h ≤ n → k = 2 ^ h →
          (n : ℝ) / (2 * lam) ≤ (w : ℝ) → SparseRelationAt d delta h k w) →
        (delta : ℝ) * lam / 16 * m * (2 : ℝ) ^ n *
          dyadicScale d n ≤ outer.cost := by
  obtain ⟨Ndata, hdata⟩ :=
    actual_boundary_data_eventually K B lam hlam hlammax hbudget
  obtain ⟨Nscale, hscale⟩ :=
    dyadic_relation_outer_eventually d delta 1 target lam hd hlam (by
      simpa using hTarget)
  let N₀ := max 2 (max Ndata Nscale)
  refine ⟨N₀, ?_⟩
  intro n hn c m hm hmc hm1 hmlog idx₀ outer houter upper sparse
  have hn₂ : 2 ≤ n := Nat.le_trans
    (Nat.le_max_left 2 (max Ndata Nscale)) hn
  have hnData : Ndata ≤ n := Nat.le_trans
    (Nat.le_max_left Ndata Nscale)
    (Nat.le_trans (Nat.le_max_right 2 (max Ndata Nscale)) hn)
  have hnScale : Nscale ≤ n := Nat.le_trans
    (Nat.le_max_right Ndata Nscale)
    (Nat.le_trans (Nat.le_max_right 2 (max Ndata Nscale)) hn)
  let overhead : ℝ := (K : ℝ) * Nat.log2 n * (2 : ℝ) ^ n / n
  obtain ⟨h, k, w, F, b, hh, hhupper, hk, hklo, _, hbLower, hbSeven,
    hbEq, hbcap, hroomR, _, _, hwlower, hwupper, hcost, hcount⟩ :=
    hdata n hnData c m overhead hm hmc hm1 hmlog (by rfl)
  have hlammn := (margin_room hn₂ hlam hbudget hmlog).1
  have hwidth : n ≤ w := by
    have hnR : 0 ≤ (n : ℝ) := by positivity
    have hfac : (1 : ℝ) ≤ 1 / (2 * lam) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * lam)).2
      nlinarith [hlammax]
    have hnr : (n : ℝ) ≤ (n : ℝ) / (2 * lam) := by
      calc
        (n : ℝ) = (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) * (1 / (2 * lam)) :=
          mul_le_mul_of_nonneg_left hfac hnR
        _ = (n : ℝ) / (2 * lam) := by ring
    exact_mod_cast le_trans hnr hwlower
  have hgap : n - h ≤ 5 * Nat.log2 n :=
    column_length hn₂ hhupper hlammn hklo hk
  have hroomR' : ((k * w + F + k * w : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa [NearBoundary.usedBits, NearBoundary.transmittedBits] using hroomR
  have hroom : k * w + F + k * w ≤ 2 ^ n := by exact_mod_cast hroomR'
  have hcost' : NearBoundary.usedBits k w F + (k : ℝ) * n + overhead ≤
      c * (2 : ℝ) ^ n := by simpa [overhead] using hcost
  obtain ⟨idx, hlow⟩ := upper h k w F hk hhupper hwidth hgap hroom hcost'
  have hsolves : SolvesGap idx (reindexOuter idx idx₀ outer)
      ⌊c * (2 : ℝ) ^ n / n⌋₊ b := by
    rw [hbEq]
    exact reindexOuter_solves idx idx₀ outer houter
  have hvol := counted_volume hlamexact hcount
  obtain ⟨f, hfallowed, hproject⟩ :=
    Filler.projection idx hroom (by omega) hbLower hbSeven hbcap hvol hlow
  obtain ⟨R, hRcost, hRpos, hRsubset⟩ :=
    hproject (reindexOuter idx idx₀ outer) hsolves
  have hRcard : (acceptedInputs R).card ≤ 2 ^ (k * w + (k * w) / 2 ^ 264) := by
    have hRsubset' := hRsubset
    rw [hbEq] at hRsubset'
    have hfallowed' := hfallowed
    rw [hbEq] at hfallowed'
    have hsubset : acceptedInputs R ⊆ Filler.allowed idx (k * w)
        ⌊(c + lam * m) * (2 : ℝ) ^ n / n⌋₊ f := by
      simpa [acceptedInputs] using hRsubset'
    have hcard := Finset.card_le_card hsubset
    exact le_trans hcard hfallowed'
  have hrel : delta * k * h * dyadicScale d h ≤ R.cost + k * w :=
    sparse h k w hh hhupper hk hwlower R hRpos hRcard
  have hcompare : R.cost + k * w ≤
      (reindexOuter idx idx₀ outer).cost + 1 * k * w := by
    calc
      R.cost + k * w ≤ (reindexOuter idx idx₀ outer).cost + k * w :=
        Nat.add_le_add_right hRcost _
      _ = (reindexOuter idx idx₀ outer).cost + 1 * k * w := by simp
  have houterScale := hscale n h k w R.cost (reindexOuter idx idx₀ outer).cost
    m ((2 : ℝ) ^ n) hnScale hh (le_of_lt hm) (by positivity) hklo hwupper
    hrel (by simpa using hcompare)
  have hrewireCost : (reindexOuter idx idx₀ outer).cost ≤ outer.cost := by
    unfold reindexOuter
    exact Research.B2.Circuit.cost_specialize _ _
  have hrewireCostR : ((reindexOuter idx idx₀ outer).cost : ℝ) ≤ (outer.cost : ℝ) := by
    exact_mod_cast hrewireCost
  exact le_trans houterScale hrewireCostR

end SuperlinearMcsp.BoundaryTransfer
