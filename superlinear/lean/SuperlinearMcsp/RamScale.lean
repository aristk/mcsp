/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BoundedRam
import SuperlinearMcsp.Storage

/-!
# The branch cutoff and the physical record slots

There are Q blocks of L/2 records, with L = 2^H. The overall clock bound is
QL/8. Addresses have a bits and one extra bit suffices to distinguish all
reserved dummy addresses. This file checks the aggregate capacity and the
per-block slot inequality.
-/

namespace SuperlinearMcsp.RamScale

open WordRead Initialization ChoiceTape BoundedRam Storage

def format (H Q a : Nat) : LogBuffer.Format where
  b := a + 1
  base := 2 ^ a
  n := Q * 2 ^ H / 8
  capacity := Q * (2 ^ H / 2)

theorem per_block {H : Nat} (hh : 4 ≤ H) :
    2 ^ H / 4 + 2 ^ H / H ≤ 2 ^ H / 2 := by
  have := Nat.div_le_div_left (a := 2 ^ H) hh (by decide)
  omega

theorem clock {H : Nat} (Q : Nat) (hh : 4 ≤ H) :
    Q * 2 ^ H / 8 ≤ Q * (2 ^ H / 4) := by
  have h : 2 ^ H = 2 ^ (H - 2) * 4 := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 2 ≤ H)]
    rw [Nat.pow_add]
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 4), ← Nat.mul_assoc]
  omega

theorem address {H Q a : Nat} (hQ : Q ≤ 2 ^ H) (ha : 2 * H ≤ a) :
    Q * 2 ^ H ≤ 2 ^ a := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ hQ) ?_
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable {H Q a : Nat} {data : Bits}

theorem fit (hH : 4 ≤ H) (hQ : Q ≤ 2 ^ H) (ha : 2 * H ≤ a)
    (hd : data.length = capacity Q H) : LogBuffer.Valid (format H Q a) data := by
  have hlen : data.length + Q * 2 ^ H / 8 ≤ Q * (2 ^ H / 2) := by
    rw [hd, capacity]
    refine Nat.le_trans (Nat.add_le_add_left (clock Q hH) _) ?_
    rw [← Nat.mul_add, Nat.add_comm]
    exact Nat.mul_le_mul_left _ (per_block hH)
  have he := address hQ ha
  have hb : Q * (2 ^ H / 2) ≤ 2 ^ a :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) he
  have := Nat.two_pow_pos a
  constructor <;> simp only [format, Nat.pow_succ] <;> omega

/-- Count the checked computations on a bit string of the prescribed length.
This uses the clipped word machine and an exact permutation check. -/
theorem counted {σ : Type} (p : Code σ) (s : Execution.State σ) (w : Nat)
    (hH : 4 ≤ H) (hQ : Q ≤ 2 ^ H) (ha : 2 * H ≤ a)
    (hd : data.length = capacity Q H) :
    LogCheck.total (clip a (a + 1) p) (.halt true) (2 ^ w) (format H Q a) data +
      LogCheck.total (clip a (a + 1) p) s (2 ^ w) (format H Q a) data =
    1 + runPaths (clip a (a + 1) p) (2 ^ w) (Q * 2 ^ H / 8) s (startMem data) :=
  BoundedRam.counted p s (w := w) rfl (fit hH hQ ha hd)

end SuperlinearMcsp.RamScale
