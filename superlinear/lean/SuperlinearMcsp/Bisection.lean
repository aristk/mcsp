/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

namespace SuperlinearMcsp.Bisection

/-- A dyadic interval, represented by its first position and the logarithm of its size. -/
structure Interval where
  start : Nat
  logSize : Nat
  deriving DecidableEq, Repr

/-- The number of positions in an interval with logarithmic size `k`. -/
def intervalSize (k : Nat) : Nat := 2 ^ k

/-- The total width of a consecutive interval of positions. -/
def intervalMass (w : Nat → Nat) (start k : Nat) : Nat :=
  ((List.range' start (intervalSize k)).map w).sum

/-- Recursively bisect intervals whose width exceeds the budget `H / 4`. -/
def subdivide (w : Nat → Nat) (H start : Nat) : Nat → List Interval
  | 0 => [{ start := start, logSize := 0 }]
  | k + 1 =>
      if H < 4 * intervalMass w start (k + 1) then
        subdivide w H start k ++
          subdivide w H (start + intervalSize k) k
      else
        [{ start := start, logSize := k + 1 }]

/-- The number of split nodes in the recursive bisection. -/
def splitCount (w : Nat → Nat) (H start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      if H < 4 * intervalMass w start (k + 1) then
        1 + splitCount w H start k +
          splitCount w H (start + intervalSize k) k
      else
        0

/-- The sum of the masses of all split nodes in the recursive bisection. -/
def splitMass (w : Nat → Nat) (H start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      if H < 4 * intervalMass w start (k + 1) then
        intervalMass w start (k + 1) + splitMass w H start k +
          splitMass w H (start + intervalSize k) k
      else
        0

theorem range'_append (start n m : Nat) :
    List.range' start n ++ List.range' (start + n) m = List.range' start (n + m) := by
  induction n generalizing start with
  | zero => simp
  | succ n ih =>
      rw [List.range'_succ]
      rw [show start + (n + 1) = (start + 1) + n by omega]
      rw [List.cons_append]
      rw [ih (start + 1)]
      rw [show n + 1 + m = n + m + 1 by omega]
      rw [List.range'_succ]

theorem pow_succ_eq_double (k : Nat) :
    intervalSize (k + 1) = intervalSize k + intervalSize k := by
  simp [intervalSize, Nat.pow_succ, Nat.mul_two]

private theorem intervalMass_append (w : Nat → Nat) (start n m : Nat) :
    ((List.range' start (n + m)).map w).sum =
      ((List.range' start n).map w).sum +
        ((List.range' (start + n) m).map w).sum := by
  rw [← range'_append start n m]
  rw [List.map_append, List.sum_append]

private theorem child_masses (w : Nat → Nat) (start k : Nat) :
    intervalMass w start (k + 1) =
      intervalMass w start k + intervalMass w (start + intervalSize k) k := by
  unfold intervalMass
  rw [pow_succ_eq_double]
  rw [intervalMass_append]

/-- Flattening the returned intervals lists every covered position exactly once, in order. -/
theorem coverage_ordered (w : Nat → Nat) (H start k : Nat) :
    (subdivide w H start k).flatMap
      (fun I => List.range' I.start (intervalSize I.logSize)) =
        List.range' start (intervalSize k) := by
  induction k generalizing start with
  | zero => simp [subdivide, intervalSize]
  | succ k ih =>
      simp only [subdivide]
      split
      · rw [List.flatMap_append]
        rw [ih start, ih (start + intervalSize k)]
        rw [pow_succ_eq_double]
        rw [← range'_append start (intervalSize k) (intervalSize k)]
      · simp [intervalSize]

/-- Every returned interval has a start divisible by its own dyadic size when the root is aligned. -/
theorem aligned_leaves (w : Nat → Nat) (H start k : Nat)
    (hstart : intervalSize k ∣ start) :
    ∀ I ∈ subdivide w H start k, intervalSize I.logSize ∣ I.start := by
  induction k generalizing start with
  | zero =>
      intro I hI
      simp only [subdivide, List.mem_singleton] at hI
      subst I
      simp [intervalSize]
  | succ k ih =>
      simp only [subdivide]
      split
      · intro I hI
        have hleft : intervalSize k ∣ start := by
          exact Nat.dvd_trans (by
            refine ⟨2, ?_⟩
            simp [intervalSize, Nat.pow_succ, Nat.mul_comm]) hstart
        have hright : intervalSize k ∣ start + intervalSize k := by
          rcases hleft with ⟨q, hq⟩
          refine ⟨q + 1, ?_⟩
          simp only [intervalSize, Nat.mul_add, Nat.mul_one] at hq ⊢
          omega
        rcases List.mem_append.mp hI with hI | hI
        · exact ih start hleft I hI
        · exact ih (start + intervalSize k) hright I hI
      · intro I hI
        simp only [List.mem_singleton] at hI
        subst I
        exact hstart

/-- Every returned interval stays inside the root interval and has no larger scale. -/
theorem leaf_bounds (w : Nat → Nat) (H start k : Nat) :
    ∀ I ∈ subdivide w H start k,
      start ≤ I.start ∧
        I.start + intervalSize I.logSize ≤ start + intervalSize k ∧
          I.logSize ≤ k := by
  induction k generalizing start with
  | zero =>
      intro I hI
      simp only [subdivide, List.mem_singleton] at hI
      subst I
      simp [intervalSize]
  | succ k ih =>
      simp only [subdivide]
      split
      · intro I hI
        rcases List.mem_append.mp hI with hI | hI
        · rcases ih start I hI with ⟨hlo, hhi, hlog⟩
          have hsize : intervalSize k ≤ intervalSize (k + 1) := by
            rw [pow_succ_eq_double]
            omega
          exact ⟨hlo, Nat.le_trans hhi (Nat.add_le_add_left hsize start),
            Nat.le_trans hlog (Nat.le_succ k)⟩
        · rcases ih (start + intervalSize k) I hI with ⟨hlo, hhi, hlog⟩
          have hpow := pow_succ_eq_double k
          constructor
          · omega
          constructor
          · omega
          · exact Nat.le_trans hlog (Nat.le_succ k)
      · intro I hI
        simp only [List.mem_singleton] at hI
        subst I
        simp [intervalSize]

/-- If each position fits the budget, all terminal intervals fit it as well. -/
theorem terminal_mass_le (w : Nat → Nat) (H start k : Nat)
    (hsingleton : ∀ p, 4 * w p ≤ H) :
    ∀ I ∈ subdivide w H start k, 4 * intervalMass w I.start I.logSize ≤ H := by
  induction k generalizing start with
  | zero =>
      intro I hI
      simp only [subdivide, List.mem_singleton] at hI
      subst I
      simp [intervalMass, intervalSize, hsingleton]
  | succ k ih =>
      simp only [subdivide]
      split
      · intro I hI
        rcases List.mem_append.mp hI with hI | hI
        · exact ih start I hI
        · exact ih (start + intervalSize k) I hI
      · intro I hI
        simp only [List.mem_singleton] at hI
        subst I
        have hbound : 4 * intervalMass w start (k + 1) ≤ H := by omega
        simpa [intervalMass] using hbound

/-- Terminal masses fit using singleton bounds only on positions in the root interval. -/
theorem terminal_mass_le_on (w : Nat → Nat) (H start k : Nat)
    (hsingleton : ∀ p, start ≤ p → p < start + intervalSize k → 4 * w p ≤ H) :
    ∀ I ∈ subdivide w H start k, 4 * intervalMass w I.start I.logSize ≤ H := by
  induction k generalizing start with
  | zero =>
      intro I hI
      simp only [subdivide, List.mem_singleton] at hI
      subst I
      apply hsingleton start (by omega) (by simp [intervalSize])
  | succ k ih =>
      simp only [subdivide]
      split
      · intro I hI
        rcases List.mem_append.mp hI with hI | hI
        · apply ih start (by
            intro p hp₁ hp₂
            apply hsingleton p hp₁
            have hsize : intervalSize k ≤ intervalSize (k + 1) := by
              rw [pow_succ_eq_double]
              omega
            omega) I hI
        · apply ih (start + intervalSize k) (by
            intro p hp₁ hp₂
            apply hsingleton p
            · omega
            · have hpow := pow_succ_eq_double k
              omega) I hI
      · intro I hI
        simp only [List.mem_singleton] at hI
        subst I
        have hbound : 4 * intervalMass w start (k + 1) ≤ H := by omega
        simpa [intervalMass] using hbound

/-- The leaf count is one plus the number of split nodes. -/
theorem leaf_count_eq_split_count (w : Nat → Nat) (H start k : Nat) :
    (subdivide w H start k).length = splitCount w H start k + 1 := by
  induction k generalizing start with
  | zero => simp [subdivide, splitCount]
  | succ k ih =>
      simp only [subdivide, splitCount]
      split
      · simp only [List.length_append, ih]
        omega
      · simp

/-- Split mass is bounded by the depth times the mass of the root interval. -/
theorem split_mass_le_depth (w : Nat → Nat) (H start k : Nat) :
    splitMass w H start k ≤ k * intervalMass w start k := by
  induction k generalizing start with
  | zero => simp [splitMass]
  | succ k ih =>
      simp only [splitMass]
      split
      · have hleft := ih start
        have hright := ih (start + intervalSize k)
        rw [child_masses]
        simp only [Nat.succ_mul, Nat.mul_add]
        omega
      · simp [intervalMass]

/-- Each split node contributes enough mass to pay `H` against the split count. -/
theorem budget_times_split_count_le (w : Nat → Nat) (H start k : Nat) :
    H * splitCount w H start k ≤ 4 * splitMass w H start k := by
  induction k generalizing start with
  | zero => simp [splitCount, splitMass]
  | succ k ih =>
      simp only [splitCount, splitMass]
      split
      · have hroot : H ≤ 4 * intervalMass w start (k + 1) := by omega
        have hleft := ih start
        have hright := ih (start + intervalSize k)
        rw [Nat.mul_add, Nat.mul_add]
        simp only [Nat.mul_one]
        omega
      · simp

/-- Global bisection cost bound: `H` times the split count is at most four times
the depth times the initial mass. -/
theorem budget_split_bound (w : Nat → Nat) (H start k : Nat) :
    H * splitCount w H start k ≤ 4 * k * intervalMass w start k := by
  calc
    H * splitCount w H start k ≤ 4 * splitMass w H start k :=
      budget_times_split_count_le w H start k
    _ ≤ 4 * (k * intervalMass w start k) :=
      Nat.mul_le_mul_left 4 (split_mass_le_depth w H start k)
    _ = 4 * k * intervalMass w start k := by simp [Nat.mul_assoc]

end SuperlinearMcsp.Bisection
