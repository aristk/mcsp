/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Transfer
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One recursive call for sixteen routing instances

Here U i denotes the cost for a batch of 16^i instances. The hypotheses
on the local circuits and the one sorting leaf are explicit. The bounds
also account for the alphabet, the number of short fields and the room
for the three-stage sort at the end.
-/

namespace SuperlinearMcsp.SingleBatch

def levels (h : ℕ) := ((h - 1).log2 + 2) / 2

def batch (h : ℕ) := 16 ^ levels h

def wordBits (h : ℕ) := h + 4 * levels h - 1

section Lengths

variable {h : ℕ}

theorem levels_iff (hh : 2 ≤ h) (e : ℕ) :
    levels h ≤ e ↔ h ^ 2 ≤ 16 ^ e := by
  have he : 16 ^ e = (2 ^ (2*e)) ^ 2 := by
    rw [← Nat.pow_mul, show 2*e*2 = 4*e by omega, Nat.pow_mul]
  rw [he, Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)]
  have he' := Nat.log2_lt (k := 2*e) (show h-1 ≠ 0 by omega)
  unfold levels
  omega

theorem minimal (hh : 2 ≤ h) : h^2 ≤ batch h ∧ batch h < 16*h^2 := by
  refine ⟨(levels_iff hh _).mp le_rfl, ?_⟩
  have ht : 1 ≤ levels h := by unfold levels; omega
  have hs : 16^(levels h - 1) < h^2 :=
    Nat.lt_of_not_ge (fun he ↦ by have := (levels_iff hh _).mpr he; omega)
  unfold batch
  calc
    16 ^ levels h = 16 ^ (levels h - 1 + 1) := by rw [Nat.sub_add_cancel ht]
    _ = 16 * 16 ^ (levels h - 1) := by rw [pow_succ, Nat.mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hs (by decide)

theorem stages (hh : 256 ≤ h) :
    4 * levels h ≤ 2 * h.log2 + 4 ∧ 8 * levels h + 1 ≤ h := by
  have hl : (h-1).log2 ≤ h.log2 := by
    apply Nat.le_of_lt_succ
    exact (Nat.log2_lt (by omega)).mpr ((Nat.sub_le h 1).trans_lt Nat.lt_log2_self)
  have he : 8 ≤ h.log2 := (Nat.le_log2 (show h ≠ 0 by omega)).mpr (by omega)
  have hb (i : ℕ) (hi : 8 ≤ i) : 4*i + 9 ≤ 2^i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases h : 8 ≤ i
      · rw [pow_succ]
        have := ih h
        omega
      · have : i = 7 := by omega
        subst i
        decide
  have := (hb _ he).trans (Nat.log2_self_le (by omega))
  unfold levels
  omega

theorem lengths (hh : 256 ≤ h) :
    2 * batch h ^ 2 ≤ 2 ^ h ∧
    batch h * 2 ^ h = 2 * 2 ^ wordBits h ∧
    h ≤ wordBits h ∧ wordBits h ≤ h + 2 * h.log2 + 3 := by
  obtain ⟨h₁, h₂⟩ := stages hh
  have hp : 1 ≤ levels h := by unfold levels; omega
  have hb : batch h = 2 ^ (4 * levels h) := by rw [Nat.pow_mul]; rfl
  rw [hb]
  unfold wordBits
  refine ⟨?_, ?_, by omega, by omega⟩
  · rw [← Nat.pow_mul, Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [← Nat.pow_add, Nat.mul_comm 2 (2 ^ _), ← Nat.pow_succ]
    congr 1
    omega

theorem alphabet (hh : 256 ≤ h) :
    2 ^ (3*h) + 4 * 2^h * levels h ≤ 2^(5*h) := by
  have hs := (stages hh).2
  have hp := Nat.lt_two_pow_self (n := h)
  have ht : 4 * levels h ≤ 2^h := by omega
  have hu : 4 * 2^h * levels h ≤ 2^(3*h) := by
    calc
      _ = 4 * levels h * 2^h := by ring
      _ ≤ 2^h * 2^h := Nat.mul_le_mul_right _ ht
      _ = 2^(h+h) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2^(3*h) * 2 := by omega
    _ = 2^(3*h+1) := (pow_succ ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem fields {w : ℕ} (hh : 256 ≤ h) (hw : 16*h ≤ w) :
    8 * (w+2*h) ≤ 9*w ∧ 2*h+3 ≤ 3*h ∧ 3*h ≤ w ∧
    16 * 4 * (2^h / 64) = 2^h ∧ 2^h / 2^20 ≤ 2^h / 64 := by
  refine ⟨by omega, by omega, by omega, ?_, Nat.div_le_div_left
    (by decide : 64 ≤ 2^20) (by decide)⟩
  exact Nat.mul_div_cancel' (pow_dvd_pow 2 (show 6 ≤ h by omega))

end Lengths

theorem recurrence (U : ℕ → ℕ) (A e : ℕ)
    (step : ∀ i, i < e → U (i + 1) ≤ A * 16 ^ (i + 1) + U i) :
    15 * U e + 16 * A ≤ 16 * A * 16 ^ e + 15 * U 0 := by
  induction e with
  | zero => simp [Nat.add_comm]
  | succ e ih =>
    have last := step e (Nat.lt_succ_self _)
    have prev := ih fun i hi ↦ step i (by omega)
    rw [pow_succ] at last ⊢
    linarith

theorem total {h : ℕ} (hh : 2 ≤ h) (U : ℕ → ℕ) (A : ℕ)
    (base : U 0 ≤ A * h^2)
    (step : ∀ i, i < levels h → U (i+1) ≤ A * 16^(i+1) + U i) :
    15 * U (levels h) ≤ 31 * A * batch h := by
  have main := recurrence U A (levels h) step
  have leaf := base.trans (Nat.mul_le_mul_left A (minimal hh).1)
  unfold batch at *
  linarith

/-- Prefixing both maps by the interval number gives the conjunction of all
field tests, including the inverse address checks. -/
def routed {K W : Type*} (a p : K → K) (x y : K → W) :=
  ∀ j, a (p j) = j ∧ x (p j) = y j

abbrev Block := Fin 16 × Fin 4

theorem combine {K W : Type*} (a p : Block → K → K) (x y : Block → K → W) :
    routed (fun j : Block × K ↦ (j.1, a j.1 j.2)) (fun j ↦ (j.1, p j.1 j.2))
      (fun j ↦ x j.1 j.2) (fun j ↦ y j.1 j.2) ↔
      ∀ i, routed (a i) (p i) (x i) (y i) := by
  simp [routed, Prod.forall]

end SuperlinearMcsp.SingleBatch
