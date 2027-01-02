/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.PaddedRouting
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Direct rounding of complete routes

One route of each ordered pair is distinguished. Round down on all other
routes and put the remainder on the distinguished route. The width of each
slot is the maximum of a fixed finite set of nonnegative linear forms, as in
the library's padded-routing model. No discretization of demand matrices is needed.
-/

noncomputable section

namespace SuperlinearMcsp.DirectRounding

open Finset PaddedRouting

variable {B I J E : Type*} [Fintype I] [Fintype B] [Fintype J] [Nonempty J]
  {β : ℝ} {w : B → ℕ} {x : Plan B I}

def rounded (w : B → ℕ) (x : Plan B I) (b : B) :=
  Simplex.blocks (x b) 1 (w b)

omit [Fintype B] in
theorem exact_demand (hx : ∀ b i, 0 ≤ x b i)
    (hs : ∀ b, ∑ i, x b i = w b) (b : B) :
    ∑ i, rounded w x b i = w b :=
  Simplex.exact_blocks (hx b) (by simp [hs])

omit [Fintype B] in
theorem overhead (hx : ∀ b i, 0 ≤ x b i)
    (hs : ∀ b, ∑ i, x b i = w b) (b : B) (i : Option I) :
    (rounded w x b i : ℝ) ≤ x b i + Fintype.card I := by
  cases i with
  | none =>
    have h := (Simplex.last_error (M := 1) (total := w b) (hx b)
      (by simp [hs]) (by decide)).2
    simpa [rounded, Simplex.amounts, sub_le_iff_le_add, add_comm] using h
  | some i =>
    have h : (rounded w x b (some i) : ℝ) ≤ x b (some i) := by
      simpa [rounded, Simplex.blocks, Simplex.down] using Nat.floor_le (hx b (some i))
    exact h.trans (le_add_of_nonneg_right (by positivity))

def extra (B I : Type*) [Fintype I] : Plan B I := fun _ _ ↦ Fintype.card I

theorem width_nonneg (u : Usage E J B I) (e : E) (hx : ∀ b i, 0 ≤ x b i) :
    0 ≤ width u e x := by
  obtain ⟨j⟩ := ‹Nonempty J›
  refine le_trans ?_ (le_sup' (fun k ↦ load u e k x) (mem_univ j))
  exact sum_nonneg fun b _ ↦ sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hx b i)

theorem padded_bound (u : Usage E J B I) (e : E)
    (hx : ∀ b i, 0 ≤ x b i) (hs : ∀ b, ∑ i, x b i = w b) :
    (bits u e (rounded w x) : ℝ) ≤ width u e x + width u e (extra B I) := by
  let v : Plan B I := fun b i ↦ rounded w x b i
  have he : width u e v = (bits u e (rounded w x) : ℝ) := by
    simpa [v] using PaddedRouting.scale u e (rounded w x) 1
  rw [← he]
  apply sup'_le
  intro j _
  refine le_trans ?_ (add_le_add (le_sup' (fun k ↦ load u e k x) (mem_univ j))
    (le_sup' (fun k ↦ load u e k (extra B I)) (mem_univ j)))
  unfold load
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro b _
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (overhead hx hs b i) (Nat.cast_nonneg _)

theorem two (hb : 1 ≤ β) (hb' : β ≤ 2) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + t) ^ β ≤ 2 * (s ^ β + t ^ β) := by
  have h := (convexOn_rpow hb).2 (show s ∈ Set.Ici 0 from hs)
    (show t ∈ Set.Ici 0 from ht) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at h
  have hp : (2 : ℝ)^β ≤ 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb').trans ?_
    norm_num
  have he : s + t = 2 * (1/2 * s + 1/2 * t) := by ring
  calc
    (s + t) ^ β = 2 ^ β * (1/2 * s + 1/2 * t) ^ β := by
      rw [he, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
    _ ≤ 4 * (1/2 * s ^ β + 1/2 * t ^ β) :=
      mul_le_mul hp h (by positivity) (by norm_num)
    _ = _ := by ring

variable [Fintype E]

def price (β : ℝ) (u : Usage E J B I) (q : B → Option I → ℕ) :=
  ∑ e, (bits u e q : ℝ) ^ β

def score (β : ℝ) (u : Usage E J B I) (q : B → Option I → ℕ) : ℕ :=
  ∑ e, ⌊(bits u e q : ℝ) ^ β⌋₊

theorem cost_bound (u : Usage E J B I) (hb : 1 ≤ β) (hb' : β ≤ 2)
    (hx : ∀ b i, 0 ≤ x b i) (hs : ∀ b, ∑ i, x b i = w b) :
    price β u (rounded w x) ≤ 2 * (cost β u x + cost β u (extra B I)) := by
  unfold cost price
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro e _
  refine le_trans (Real.rpow_le_rpow (by positivity) (padded_bound u e hx hs) (by linarith)) ?_
  exact two hb hb' (width_nonneg u e hx) (width_nonneg u e (fun _ _ ↦ Nat.cast_nonneg _))

/-- The extra term depends only on the graph, allowed routes and exponent. -/
theorem optimal (u : Usage E J B I) (hb : 1 ≤ β) (hb' : β ≤ 2)
    (hx : ∀ b i, 0 ≤ x b i) (hs : ∀ b, ∑ i, x b i = w b)
    (q : B → Option I → ℕ)
    (hq : ∀ r : B → Option I → ℕ, (∀ b, ∑ i, r b i = w b) → score β u q ≤ score β u r) :
    price β u q ≤ 2 * cost β u x + (2 * cost β u (extra B I) + Fintype.card E) := by
  have h₀ : price β u q ≤ (score β u q : ℝ) + Fintype.card E := by
    unfold score price
    rw [Nat.cast_sum]
    simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun e _ ↦
      (Nat.lt_floor_add_one ((bits u e q : ℝ) ^ β)).le)
  have h₁ : (score β u q : ℝ) ≤ score β u (rounded w x) :=
    Nat.cast_le.mpr (hq _ (exact_demand hx hs))
  have h₂ : (score β u (rounded w x) : ℝ) ≤ price β u (rounded w x) := by
    unfold score price
    rw [Nat.cast_sum]
    exact sum_le_sum fun _ _ ↦ Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  linarith only [h₀, h₁, h₂, cost_bound u hb hb' hx hs]

/-- Choose the integer plan from the demands alone. The very same choice
works simultaneously for every feasible fractional plan, with all ties allowed. -/
theorem choose (u : Usage E J B I) (hb : 1 ≤ β) (hb' : β ≤ 2) (w : B → ℕ) :
    ∃ q : B → Option I → ℕ, (∀ b, ∑ i, q b i = w b) ∧
      (∀ r : B → Option I → ℕ, (∀ b, ∑ i, r b i = w b) → score β u q ≤ score β u r) ∧
      ∀ x : Plan B I, (∀ b i, 0 ≤ x b i) → (∀ b, ∑ i, x b i = w b) →
        price β u q ≤ 2 * cost β u x + (2 * cost β u (extra B I) + Fintype.card E) := by
  classical
  let possible := fun n : ℕ ↦ ∃ q : B → Option I → ℕ,
    (∀ b, ∑ i, q b i = w b) ∧ score β u q = n
  have hex : ∃ n, possible n := by
    let r : B → Option I → ℕ := fun b i ↦ if i = none then w b else 0
    exact ⟨_, r, by simp [r], rfl⟩
  obtain ⟨q, hq, hn⟩ := Nat.find_spec hex
  have hmin (r : B → Option I → ℕ) (hr : ∀ b, ∑ i, r b i = w b) :
      score β u q ≤ score β u r := hn.le.trans (Nat.find_min' hex ⟨r, hr, rfl⟩)
  exact ⟨q, hq, hmin, fun _ hx hs ↦ optimal u hb hb' hx hs q hmin⟩

end SuperlinearMcsp.DirectRounding
