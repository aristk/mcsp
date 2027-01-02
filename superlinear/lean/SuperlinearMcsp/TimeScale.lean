/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Growth

namespace SuperlinearMcsp.TimeScale

/-- The dyadic range hypotheses make `n` exactly `Nat.log2 H`. -/
theorem dyadic_log2_index (n H : Nat) (hlower : 2 ^ n ≤ H)
    (hupper : H < 2 ^ (n + 1)) : Nat.log2 H = n := by
  apply (Nat.log2_eq_iff (by omega : H ≠ 0)).2
  exact ⟨hlower, hupper⟩

private theorem div_by_larger_le (n big small : Nat) (hsmall : small ≤ big)
    (hpos : 0 < small) : n / big ≤ n / small := by
  apply (Nat.le_div_iff_mul_le hpos).2
  calc
    (n / big) * small ≤ (n / big) * big := Nat.mul_le_mul_left _ hsmall
    _ ≤ n := by simpa [Nat.mul_comm] using Nat.div_mul_le_self n big

private theorem three_eight_mul_eq (a b : Nat) : 3 * (8 * a * b) = 24 * a * b := by
  have hcoef : 3 * 8 = 24 := by decide
  calc
    3 * (8 * a * b) = (3 * 8) * (a * b) := by ac_rfl
    _ = 24 * (a * b) := by rw [hcoef]
    _ = 24 * a * b := by ac_rfl

/-- The three normalized §9.5 time terms are eventually smaller than the base budget. -/
theorem time_scale_eventually (c k A : Nat) (hA : 101 ≤ A) :
    ∃ N : Nat, ∀ n H base g z x : Nat,
      N ≤ n →
      2 ^ n ≤ H → H < 2 ^ (n + 1) →
      g * 2 ^ (n / 2) * 2 ^ (3 * n / 4) ≤
        c * base * H * 2 ^ (n / (4 * A) + 1) →
      z * 2 ^ (n / A) ≤ c * base * H * 2 ^ (n / (4 * A) + 1) →
      x * H ≤ c * base →
      8 * (n + 1) ^ k *
          (H * (g * 2 ^ (n / 16 + 1)) + z + H * x) ≤ H * base := by
  have hApos : 0 < A := by omega
  rcases SuperlinearMcsp.Growth.polylog_absorbed (24 * c) k (2 * A)
      (by omega : 0 < 2 * A) with ⟨Npoly, hpoly⟩
  let N := max Npoly (8 * A)
  refine ⟨N, ?_⟩
  intro n H base g z x hn hHlo hHhi hgroup hshared hexternal
  have hnpoly : 24 * c * (n + 1) ^ k ≤ 2 ^ (n / (2 * A)) :=
    hpoly n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hnlarge : 8 * A ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  let t : Nat := n / A
  let e : Nat := n / (4 * A) + 1
  let U : Nat := 2 ^ (n / 16 + 1)
  let W : Nat := 2 ^ (n / 2)
  let J : Nat := 2 ^ (3 * n / 4)
  let P : Nat := (n + 1) ^ k
  have hhalf : n / (2 * A) = t / 2 := by
    dsimp [t]
    calc
      n / (2 * A) = n / (A * 2) := by congr 1 <;> omega
      _ = n / A / 2 := (Nat.div_div_eq_div_mul n A 2).symm
  have hquarter : n / (4 * A) = t / 4 := by
    dsimp [t]
    calc
      n / (4 * A) = n / (A * 4) := by congr 1 <;> omega
      _ = n / A / 4 := (Nat.div_div_eq_div_mul n A 4).symm
  have htlarge : 8 ≤ t := by
    apply (Nat.le_div_iff_mul_le hApos).2
    omega
  have hhalfcoarse : n / (2 * A) ≤ n / 200 :=
    div_by_larger_le n (2 * A) 200 (by omega) (by omega)
  have hquartercoarse : n / (4 * A) ≤ n / 400 :=
    div_by_larger_le n (4 * A) 400 (by omega) (by omega)
  have hexpGroup : n / (2 * A) + (n + 1) + e + (n / 16 + 1) ≤
      n / 2 + 3 * n / 4 := by
    dsimp [e]
    omega
  have hexpShared : n / (2 * A) + e ≤ t := by
    dsimp [e, t]
    rw [hhalf, hquarter]
    omega
  have hpolyGroup : (24 * c * P) * H * 2 ^ e * U ≤ W * J := by
    calc
      (24 * c * P) * H * 2 ^ e * U ≤
          2 ^ (n / (2 * A)) * 2 ^ (n + 1) * 2 ^ e * 2 ^ (n / 16 + 1) := by
        have hprod := Nat.mul_le_mul hnpoly (Nat.le_of_lt hHhi)
        calc
          (24 * c * P) * H * 2 ^ e * U =
              ((24 * c * P) * H) * (2 ^ e * U) := by ac_rfl
          _ ≤ (2 ^ (n / (2 * A)) * 2 ^ (n + 1)) * (2 ^ e * U) :=
            Nat.mul_le_mul_right _ hprod
          _ = 2 ^ (n / (2 * A)) * 2 ^ (n + 1) * 2 ^ e * 2 ^ (n / 16 + 1) := by
            simp [U, Nat.mul_assoc]
      _ = 2 ^ (n / (2 * A) + (n + 1) + e + (n / 16 + 1)) := by
        simp only [← Nat.pow_add]
      _ ≤ 2 ^ (n / 2 + 3 * n / 4) := Nat.pow_le_pow_right (by omega) hexpGroup
      _ = W * J := by simp [W, J, Nat.pow_add]
  have hgroup_scaled :
      (24 * P) * (H * (g * U)) * (W * J) ≤ (H * base) * (W * J) := by
    calc
      (24 * P) * (H * (g * U)) * (W * J) =
          ((24 * P) * H * U) * (g * W * J) := by ac_rfl
      _ ≤ ((24 * P) * H * U) * (c * base * H * 2 ^ e) :=
        Nat.mul_le_mul_left _ hgroup
      _ = (H * base) * ((24 * c * P) * H * 2 ^ e * U) := by ac_rfl
      _ ≤ (H * base) * (W * J) := Nat.mul_le_mul_left _ hpolyGroup
  have hWJpos : 0 < W * J := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hgroup_term : (24 * P) * (H * (g * U)) ≤ H * base :=
    Nat.le_of_mul_le_mul_right hgroup_scaled hWJpos
  have hshared_factor : (24 * P * c) * 2 ^ e ≤ 2 ^ t := by
    calc
      (24 * P * c) * 2 ^ e = (24 * c * P) * 2 ^ e := by ac_rfl
      _ ≤ 2 ^ (n / (2 * A)) * 2 ^ e := Nat.mul_le_mul_right _ (by simpa [P] using hnpoly)
      _ = 2 ^ (n / (2 * A) + e) := by rw [← Nat.pow_add]
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hexpShared
  have hshared_scaled :
      (24 * P) * z * 2 ^ t ≤ (H * base) * 2 ^ t := by
    calc
      (24 * P) * z * 2 ^ t = (24 * P) * (z * 2 ^ t) := by ac_rfl
      _ ≤ (24 * P) * (c * base * H * 2 ^ e) := Nat.mul_le_mul_left _ hshared
      _ = (H * base) * ((24 * P * c) * 2 ^ e) := by ac_rfl
      _ ≤ (H * base) * 2 ^ t := Nat.mul_le_mul_left _ hshared_factor
  have htpos : 0 < 2 ^ t := Nat.pow_pos (by omega)
  have hshared_term : (24 * P) * z ≤ H * base :=
    Nat.le_of_mul_le_mul_right hshared_scaled htpos
  have hpoly_le_H : 24 * P * c ≤ H := by
    calc
      24 * P * c = 24 * c * P := by ac_rfl
      _ ≤ 2 ^ (n / (2 * A)) := by simpa [P] using hnpoly
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (Nat.div_le_self n (2 * A))
      _ ≤ H := hHlo
  have hthird_term : (24 * P) * (H * x) ≤ H * base := by
    calc
      (24 * P) * (H * x) = (24 * P) * (x * H) := by ac_rfl
      _ ≤ (24 * P) * (c * base) := Nat.mul_le_mul_left _ hexternal
      _ = (24 * P * c) * base := by ac_rfl
      _ ≤ H * base := Nat.mul_le_mul_right base hpoly_le_H
  have hsum : 8 * P * (H * (g * U)) + 8 * P * z + 8 * P * (H * x) ≤
      H * base := by
    have h₁ : 3 * (8 * P * (H * (g * U))) ≤ H * base := by
      calc
        3 * (8 * P * (H * (g * U))) = 24 * P * (H * (g * U)) :=
          three_eight_mul_eq P (H * (g * U))
        _ ≤ H * base := hgroup_term
    have h₂ : 3 * (8 * P * z) ≤ H * base := by
      calc
        3 * (8 * P * z) = 24 * P * z := three_eight_mul_eq P z
        _ ≤ H * base := hshared_term
    have h₃ : 3 * (8 * P * (H * x)) ≤ H * base := by
      calc
        3 * (8 * P * (H * x)) = 24 * P * (H * x) := three_eight_mul_eq P (H * x)
        _ ≤ H * base := hthird_term
    omega
  calc
    8 * P * (H * (g * U) + z + H * x) =
        8 * P * (H * (g * U)) + 8 * P * z + 8 * P * (H * x) := by
          simp [Nat.mul_add, Nat.mul_assoc]
    _ ≤ H * base := hsum

end SuperlinearMcsp.TimeScale
