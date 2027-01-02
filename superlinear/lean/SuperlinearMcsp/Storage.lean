/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Growth
import SuperlinearMcsp.Packet

/-!
# An input long enough to store the plan and all table banks

We allow arbitrary fixed constants for pointer lengths, the number of banks
and the header, and keep the floor in q = 2^H / H. The size calculation does
not inspect the data whose addresses the plan describes.
-/

namespace SuperlinearMcsp.Storage

open Packet WordRead

def capacity (Q H : Nat) := Q * (2 ^ H / H)

def image (Q H : Nat) (plan tables : Bits) := pad (capacity Q H) (plan ++ tables)

theorem load (Q H : Nat) (plan tables : Bits)
    (h : plan.length + tables.length ≤ capacity Q H) :
    (image Q H plan tables).length = capacity Q H ∧
    (image Q H plan tables).take plan.length = plan ∧
    ((image Q H plan tables).drop plan.length).take tables.length = tables := by
  refine ⟨pad_length (by simpa only [List.length_append] using h), ?_⟩
  simp only [image, pad, List.append_assoc, List.take_left, List.drop_left, and_self]

theorem half (H : Nat) (hp : 0 < H) : 2 ^ H ≤ 2 * H * (2 ^ H / H) := by
  have ha := Nat.div_add_mod (2 ^ H) H
  have hb := Nat.mod_lt (2 ^ H) hp
  have hc := Nat.le_mul_of_pos_right H (Nat.div_pos (Nat.le_of_lt Nat.lt_two_pow_self) hp)
  rw [Nat.mul_assoc]
  omega

variable {Q H n m Y A c : Nat}

theorem plan_cost (hn : 16 ≤ n) (hH : H < 2 ^ (n + 1)) (hA : 101 ≤ A)
    (hm : m ≤ 2 ^ H * H * 2 ^ (n / (4 * A) + 1)) (hq : Y * 2 ^ (4 * n) ≤ Q)
    (hc : 4 * c ≤ 2 ^ (n / 4)) :
    4 * H * (c * m * Y * 2 ^ (n / 16 + 1) * H) ≤ Q * 2 ^ H := by
  let e := n / (4 * A) + 1
  let u := n / 16 + 1
  have he : e ≤ n / 4 + 1 :=
    Nat.succ_le_succ (Nat.div_le_div_left (by omega) (by decide))
  have hsmall : 4 * c * H ^ 3 * 2 ^ e * 2 ^ u ≤ 2 ^ (4 * n) := by
    calc
      _ ≤ 2 ^ (n / 4) * (2 ^ (n + 1)) ^ 3 * 2 ^ e * 2 ^ u :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul hc (Nat.pow_le_pow_left (Nat.le_of_lt hH) 3)))
      _ = 2 ^ (n / 4 + (n + 1) * 3 + e + u) := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [u]; omega)
  calc
    _ ≤ 4 * H * (c * (2 ^ H * H * 2 ^ e) * Y * 2 ^ u * H) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))))
    _ = Y * (4 * c * H ^ 3 * 2 ^ e * 2 ^ u) * 2 ^ H := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left Y hsmall) hq)

theorem table_cost (hq : 0 < Q) (hc : 4 * c * (H + 1) ^ 2 ≤ 2 ^ (H / 2)) :
    4 * H * (c * H * 2 ^ (H / 2)) ≤ Q * 2 ^ H := by
  calc
    _ = 4 * c * H ^ 2 * 2 ^ (H / 2) := by
      rw [Nat.pow_two]
      ac_rfl
    _ ≤ 2 ^ (H / 2) * 2 ^ (H / 2) :=
      Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.le_succ H) 2)) hc)
    _ = 2 ^ (H / 2 + H / 2) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ hq

/-- Count a fixed number of tables, including the independent final-layer bank.
The plan allowance includes all fixed-size headers and pointer fields. -/
theorem fits_eventually (c A : Nat) (hA : 101 ≤ A) :
    ∃ N : Nat, ∀ n H m Y Q : Nat, N ≤ n → 2 ^ n ≤ H → H < 2 ^ (n + 1) →
      m ≤ 2 ^ H * H * 2 ^ (n / (4 * A) + 1) → Y * 2 ^ (4 * n) ≤ Q → 0 < Q →
      c * m * Y * 2 ^ (n / 16 + 1) * H + c * H * 2 ^ (H / 2) ≤ capacity Q H := by
  obtain ⟨n₀, h₀⟩ := Growth.polylog_absorbed (4 * c) 0 4 (by decide)
  obtain ⟨n₁, h₁⟩ := Growth.polylog_absorbed (4 * c) 2 2 (by decide)
  refine ⟨16 + n₀ + n₁, ?_⟩
  intro n H m Y Q hn hlo hhi hm hq hp
  have hnH := Nat.lt_of_lt_of_le Nat.lt_two_pow_self hlo
  have hH : 0 < H := by omega
  have hc : 4 * c ≤ 2 ^ (n / 4) := by simpa using h₀ n (by omega)
  have ht := table_cost hp (h₁ H (by omega))
  have hplan := plan_cost (by omega) hhi hA hm hq hc
  have hb : Q * 2 ^ H ≤ 2 * H * capacity Q H := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ (half H hH)) ?_
    unfold capacity
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 4) hH)
  rw [Nat.mul_add, show 4 * H * capacity Q H = 2 * (2 * H * capacity Q H) by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]]
  omega

end SuperlinearMcsp.Storage
