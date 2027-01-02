/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Std

/-!
# Finite scales in the batch-to-routing reduction

The construction in sections 6 and 7 supplies the local costs and the
recurrence. This file derives the cost and length inequalities at each
individual length. No infinite sequence assumption is needed here.
-/

namespace SuperlinearMcsp.Transfer

/-- For h ≥ 2 this is the least q with h³ ≤ 2^q. -/
def levels (h : Nat) := (h ^ 3 - 1).log2 + 1

def batch (h : Nat) := 4 ^ levels h

def wordBits (h : Nat) := h + 2 * levels h - 1

theorem cube (h : Nat) : h ^ 3 ≤ 2 ^ levels h := by
  have hh := Nat.lt_log2_self (n := h ^ 3 - 1)
  unfold levels
  omega

theorem levels_minimal {h : Nat} (hh : 2 ≤ h) (e : Nat) (he : h ^ 3 ≤ 2 ^ e) :
    levels h ≤ e := by
  have hn : 2 ^ 3 ≤ h ^ 3 := Nat.pow_le_pow_left hh 3
  have hn' : h ^ 3 - 1 ≠ 0 := by omega
  exact Nat.succ_le_of_lt ((Nat.log2_lt hn').mpr (by omega))

theorem levels_le {h : Nat} (hh : 2 ≤ h) : levels h ≤ 3 * (h.log2 + 1) := by
  apply levels_minimal hh
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) 3

private theorem scale_room {i : Nat} (hi : 8 ≤ i) : 12 * (i + 1) + 1 ≤ 2 ^ i := by
  induction i with
  | zero => omega
  | succ i ih =>
      by_cases h : 8 ≤ i
      · rw [Nat.pow_succ]
        have := ih h
        omega
      · have : i = 7 := by omega
        subst i
        decide

theorem stage_room {h : Nat} (hh : 256 ≤ h) : 4 * levels h + 1 ≤ h := by
  have hn : h ≠ 0 := by omega
  have hi : 8 ≤ h.log2 := (Nat.le_log2 hn).mpr (by omega)
  have := Nat.le_trans (scale_room hi) (Nat.log2_self_le hn)
  have := levels_le (show 2 ≤ h by omega)
  omega

theorem batch_pow (h : Nat) : batch h = 2 ^ (2 * levels h) := by
  rw [Nat.pow_mul]
  rfl

theorem lengths {h : Nat} (hh : 256 ≤ h) :
    2 * batch h ^ 2 ≤ 2 ^ h ∧
    batch h * 2 ^ h = 2 * 2 ^ wordBits h ∧
    h ≤ wordBits h ∧ wordBits h ≤ h + 6 * (h.log2 + 1) := by
  have he := stage_room hh
  have hm := levels_le (show 2 ≤ h by omega)
  have hp : 1 ≤ levels h := by unfold levels; omega
  rw [batch_pow]
  unfold wordBits
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [← Nat.pow_mul, Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← Nat.pow_add, Nat.mul_comm 2 (2 ^ _), ← Nat.pow_succ]
    congr 1
    omega

/-- The factor 2^e counts leaves. Keeping the last internal term on
the left avoids a subtraction in the induction. -/
theorem recursion (U : Nat → Nat) (I e : Nat)
    (step : ∀ i, i < e → U (i + 1) ≤ I * 4 ^ (i + 1) + 2 * U i) :
    U e + 2 * I * 2 ^ e ≤ 2 * I * 4 ^ e + 2 ^ e * U 0 := by
  induction e with
  | zero => simp [Nat.add_comm]
  | succ e ih =>
      have last := step e (Nat.lt_succ_self _)
      have prev := ih fun i hi => step i (by omega)
      rw [Nat.pow_succ] at last
      rw [Nat.pow_succ, Nat.pow_succ]
      rw [← Nat.mul_assoc I] at last
      rw [Nat.mul_assoc 2 I, Nat.mul_assoc 2 I (4 ^ e)] at prev
      rw [Nat.mul_assoc 2 I, Nat.mul_assoc 2 I (4 ^ e * 4),
        ← Nat.mul_assoc I, ← Nat.mul_assoc I,
        show 2 ^ e * 2 * U 0 = 2 * (2 ^ e * U 0) by ac_rfl]
      omega

theorem batch_cost (h w S C : Nat) (U : Nat → Nat)
    (leaf : U 0 ≤ C * 2 ^ h * w * h ^ 2)
    (step : ∀ i, i < levels h →
      U (i + 1) ≤ C * (S + 2 ^ h * w) * 4 ^ (i + 1) + 2 * U i) :
    U (levels h) ≤ 3 * C * batch h * (S + 2 ^ h * w) := by
  let e := levels h
  let I := C * (S + 2 ^ h * w)
  have hh : h ^ 2 ≤ 2 ^ e := by
    by_cases hz : h = 0
    · simp [hz]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 2 ≤ 3)) (cube h)
  have hleaf : U 0 ≤ I * 2 ^ e := by
    apply Nat.le_trans leaf
    rw [Nat.mul_assoc C]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left C (Nat.le_add_left _ _)) hh
  have r : U e + 2 * I * 2 ^ e ≤ 2 * I * 4 ^ e + 2 ^ e * U 0 :=
    recursion U I e step
  have hleaves : 2 ^ e * U 0 ≤ I * 4 ^ e := by
    calc
      _ ≤ 2 ^ e * (I * 2 ^ e) := Nat.mul_le_mul_left _ hleaf
      _ = I * (2 ^ e * 2 ^ e) := by ac_rfl
      _ = I * 4 ^ e := by rw [← Nat.mul_pow]
  calc
    _ ≤ 2 * I * 4 ^ e + I * 4 ^ e :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans r (Nat.add_le_add_left hleaves _))
    _ = 3 * I * 4 ^ e := by rw [Nat.mul_assoc 2 I, Nat.mul_assoc 3 I]; omega
    _ = _ := by unfold I batch e; ac_rfl

/-- The gate accounting for Proposition 9 at a single length, with a
separate coefficient for the constant number of calls of the batch test. -/
theorem one_length (h w S C F : Nat) (U : Nat → Nat) (R : Nat)
    (leaf : U 0 ≤ C * 2 ^ h * w * h ^ 2)
    (step : ∀ i, i < levels h →
      U (i + 1) ≤ C * (S + 2 ^ h * w) * 4 ^ (i + 1) + 2 * U i)
    (sort : R ≤ F * U (levels h) + F * batch h * (2 ^ h * w)) :
    R ≤ (3 * C + 1) * F * batch h * (S + 2 ^ h * w) := by
  have b := batch_cost h w S C U leaf step
  calc
    R ≤ _ := sort
    _ ≤ F * (3 * C * batch h * (S + 2 ^ h * w)) +
        F * batch h * (S + 2 ^ h * w) :=
      Nat.add_le_add (Nat.mul_le_mul_left F b)
        (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    _ = _ := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul]
      congr 1 <;> ac_rfl

/-- An explicit lower threshold for the dyadic logarithm of the word length H. -/
def cutoff (C A : Nat) := (4 * C).log2 * (8 * A) + 8 * A

theorem dyadic {C A n : Nat} (hA : 0 < A) (hn : cutoff C A ≤ n) :
    2 * C * 2 ^ (n / (8 * A) + 1) ≤ 2 ^ (n / (4 * A)) := by
  let e := n / (8 * A)
  have he : (4 * C).log2 + 1 ≤ e := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 8 * A)).mpr
    rwa [Nat.add_mul, Nat.one_mul]
  have hC : 4 * C ≤ 2 ^ e := Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.pow_le_pow_right (by decide) he)
  have hq : e + e ≤ n / (4 * A) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4 * A)).mpr
    rw [show (e + e) * (4 * A) = e * (8 * A) by
      rw [Nat.add_mul, ← Nat.mul_add]; congr 1; omega]
    exact Nat.div_mul_le_self n (8 * A)
  calc
    2 * C * 2 ^ (e + 1) = 4 * C * 2 ^ e := by
      rw [Nat.pow_succ, show 4 = 2 * 2 by decide]
      ac_rfl
    _ ≤ 2 ^ e * 2 ^ e := Nat.mul_le_mul_right _ hC
    _ = 2 ^ (e + e) := (Nat.pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hq

/-- A direct forward implication. A sparse test with exponent 1/(8A)
would give a routing test in the 1/(4A) allowance at this same scale. -/
theorem route {h w S C R A : Nat} (hh : 256 ≤ h) (hA : 0 < A)
    (hn : cutoff C A ≤ (wordBits h).log2)
    (construction : R ≤ C * batch h * (S + 2 ^ h * w))
    (small : S + 2 ^ h * w ≤ 2 ^ h * h * 2 ^ (h.log2 / (8 * A) + 1)) :
    R ≤ 2 ^ wordBits h * wordBits h * 2 ^ ((wordBits h).log2 / (4 * A)) := by
  let H := wordBits h
  let e := h.log2 / (8 * A) + 1
  obtain ⟨_, hlen, hle, _⟩ := lengths hh
  have hl : h.log2 ≤ H.log2 :=
    (Nat.le_log2 (by dsimp [H]; omega : H ≠ 0)).mpr
      (Nat.le_trans (Nat.log2_self_le (by omega)) hle)
  have hcost : 2 * C * 2 ^ e ≤ 2 ^ (H.log2 / (4 * A)) := by
    have hl' : e ≤ H.log2 / (8 * A) + 1 := Nat.succ_le_succ (Nat.div_le_div_right hl)
    exact Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hl'))
      (dyadic hA hn)
  calc
    R ≤ C * batch h * (2 ^ h * h * 2 ^ e) :=
      Nat.le_trans construction (Nat.mul_le_mul_left _ small)
    _ = C * (batch h * 2 ^ h) * h * 2 ^ e := by ac_rfl
    _ = 2 ^ H * h * (2 * C * 2 ^ e) := by rw [hlen]; unfold H; ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hle) hcost

end SuperlinearMcsp.Transfer
