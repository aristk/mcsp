/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShiftLeg

/-!
# Consecutive words differ by a low-bit boundary mask

For every adjacent pair of words, the carry boundary determines a mask of
the form `00…0011…11`.  XOR with this mask takes the first word to the next;
the same mask takes the second word back to the first.
-/

namespace SuperlinearMcsp.BoundaryMasks

open Router
open scoped Classical

/-- The mask that toggles bits zero through `d`, inclusive. -/
def boundary {ℓ : ℕ} (d : Fin ℓ) : Router.Word ℓ :=
  ⟨2 ^ (d.val + 1) - 1, by
    have hle : d.val + 1 ≤ ℓ := by omega
    have hpow : 2 ^ (d.val + 1) ≤ 2 ^ ℓ :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hlt : 2 ^ (d.val + 1) - 1 < 2 ^ (d.val + 1) :=
      Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    exact hlt.trans_le hpow⟩

@[simp] theorem boundary_val {ℓ : ℕ} (d : Fin ℓ) :
    (boundary d).val = 2 ^ (d.val + 1) - 1 := rfl

/-- XOR of two initial strings of ones is the first power of two past them. -/
theorem low_ones_xor (k : ℕ) :
    (2 ^ k - 1) ^^^ (2 ^ (k + 1) - 1) = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hp1 : 2 ^ (k + 1) = 2 ^ k * 2 := by
        rw [Nat.pow_succ]
      have hp2 : 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := by
        rw [Nat.pow_succ]
      have haDiv : (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 := by
        rw [hp1]
        omega
      have hbDiv : (2 ^ (k + 2) - 1) / 2 = 2 ^ (k + 1) - 1 := by
        rw [hp2]
        omega
      have haMod : (2 ^ (k + 1) - 1) % 2 = 1 := by
        have hodd : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
          rw [hp1]
          have hsub : 2 ^ k - 1 + 1 = 2 ^ k :=
            Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.two_pow_pos k))
          rw [← hsub, Nat.add_mul]
          omega
        rw [hodd]
        have hmul : 2 * (2 ^ k - 1) = (2 ^ k - 1) * 2 := Nat.mul_comm _ _
        rw [hmul]
        simp [Nat.add_mod]
      have hbMod : (2 ^ (k + 2) - 1) % 2 = 1 := by
        have hodd : 2 ^ (k + 2) - 1 = 2 * (2 ^ (k + 1) - 1) + 1 := by
          rw [hp2]
          have hsub : 2 ^ (k + 1) - 1 + 1 = 2 ^ (k + 1) :=
            Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.two_pow_pos (k + 1)))
          rw [← hsub, Nat.add_mul]
          omega
        rw [hodd]
        have hmul : 2 * (2 ^ (k + 1) - 1) = (2 ^ (k + 1) - 1) * 2 := Nat.mul_comm _ _
        rw [hmul]
        simp [Nat.add_mod]
      have hdiv :
          ((2 ^ (k + 1) - 1) ^^^ (2 ^ (k + 2) - 1)) / 2 = 2 ^ k := by
        calc
          _ = (2 ^ (k + 1) - 1) / 2 ^^^ (2 ^ (k + 2) - 1) / 2 := by
            simpa [pow_one] using
              (Nat.xor_div_two_pow (a := 2 ^ (k + 1) - 1)
                (b := 2 ^ (k + 2) - 1) (n := 1))
          _ = 2 ^ k := by rw [haDiv, hbDiv, ih]
      have hmod :
          ((2 ^ (k + 1) - 1) ^^^ (2 ^ (k + 2) - 1)) % 2 = 0 := by
        calc
          _ = (2 ^ (k + 1) - 1) % 2 ^^^ (2 ^ (k + 2) - 1) % 2 := by
            simpa [pow_one] using
              (Nat.xor_mod_two_pow (a := 2 ^ (k + 1) - 1)
                (b := 2 ^ (k + 2) - 1) (n := 1))
          _ = 0 := by rw [haMod, hbMod]; rfl
      have hrec := Nat.div_add_mod
        ((2 ^ (k + 1) - 1) ^^^ (2 ^ (k + 2) - 1)) 2
      rw [hdiv, hmod] at hrec
      calc
        (2 ^ (k + 1) - 1) ^^^ (2 ^ (k + 2) - 1) = 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem xor_boundary_succ (i d : ℕ)
    (hiMod : i % 2 ^ (d + 1) = 2 ^ d - 1) :
    i ^^^ (2 ^ (d + 1) - 1) = i + 1 := by
  have hp : 0 < 2 ^ (d + 1) := Nat.two_pow_pos _
  have hmLt : 2 ^ (d + 1) - 1 < 2 ^ (d + 1) :=
    Nat.sub_lt (Nat.two_pow_pos _) (by decide)
  have hmDiv : (2 ^ (d + 1) - 1) / 2 ^ (d + 1) = 0 :=
    Nat.div_eq_of_lt hmLt
  have hmMod : (2 ^ (d + 1) - 1) % 2 ^ (d + 1) = 2 ^ (d + 1) - 1 :=
    Nat.mod_eq_of_lt hmLt
  have hdiv :
      (i ^^^ (2 ^ (d + 1) - 1)) / 2 ^ (d + 1) = i / 2 ^ (d + 1) := by
    rw [Nat.xor_div_two_pow, hmDiv]
    simp
  have hxMod :
      (i ^^^ (2 ^ (d + 1) - 1)) % 2 ^ (d + 1) = 2 ^ d := by
    rw [Nat.xor_mod_two_pow, hiMod, hmMod]
    exact low_ones_xor d
  have hiDecomp := Nat.div_add_mod i (2 ^ (d + 1))
  rw [hiMod] at hiDecomp
  have hxDecomp := (Nat.div_mod_unique hp).1 ⟨hdiv, hxMod⟩
  omega

/-- Every consecutive pair of `ℓ`-bit words is related by a boundary mask. -/
theorem exists_boundary_xor {ℓ : ℕ} (i j : Router.Word ℓ)
    (hij : i.val + 1 = j.val) :
    ∃ d : Fin ℓ, ShiftLeg.xor i (boundary d) = j := by
  have hjpos : 0 < j.val := by omega
  let good : Finset ℕ := (Finset.range (ℓ + 1)).filter
    (fun k ↦ j.val % 2 ^ k = 0)
  have hgood : good.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [good, Finset.mem_filter, Finset.mem_range]
    constructor
    · omega
    · simp only [pow_zero, Nat.mod_one]
  let k := good.max' hgood
  have hkMem : k ∈ good := by
    dsimp [k]
    exact Finset.max'_mem good hgood
  have hklt : k < ℓ := by
    have hkRange : k < ℓ + 1 := by
      exact Finset.mem_range.mp ((Finset.mem_filter.mp hkMem).1)
    by_contra hnot
    have heq : k = ℓ := by omega
    have hz : j.val % 2 ^ ℓ = 0 := by
      simpa [heq] using (Finset.mem_filter.mp hkMem).2
    rw [Nat.mod_eq_of_lt j.isLt] at hz
    omega
  have hkdiv : j.val % 2 ^ k = 0 := (Finset.mem_filter.mp hkMem).2
  have hnext : j.val % 2 ^ (k + 1) ≠ 0 := by
    intro hz
    have hnextMem : k + 1 ∈ good := by
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_range.mpr (by omega)
      · exact hz
    have hle := Finset.le_max' good (k + 1) hnextMem
    omega
  let q := 2 ^ k
  let p := 2 ^ (k + 1)
  have hqpos : 0 < q := by dsimp [q]; exact Nat.two_pow_pos _
  have hpEq : p = 2 * q := by
    dsimp [p, q]
    rw [Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hzlt : j.val % p < p := Nat.mod_lt _ (by dsimp [p]; exact Nat.two_pow_pos _)
  have hzmod : (j.val % p) % q = 0 := by
    dsimp [p, q]
    rw [Nat.mod_mod_of_dvd j.val (by
      exact Nat.pow_dvd_pow 2 (by omega))]
    exact hkdiv
  have hzneq : j.val % p ≠ 0 := by
    intro hz
    apply hnext
    simpa [p] using hz
  have hqdivLt : (j.val % p) / q < 2 := by
    apply (Nat.div_lt_iff_lt_mul hqpos).2
    rw [hpEq]
    simpa [hpEq] using hzlt
  have hqdivNe : (j.val % p) / q ≠ 0 := by
    intro hz
    have hdecomp := Nat.div_add_mod (j.val % p) q
    rw [hz, hzmod] at hdecomp
    have hzero : j.val % p = 0 := by omega
    exact hzneq hzero
  have hqdiv : (j.val % p) / q = 1 := by
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ hqdivLt
    · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hqdivNe)
  have hzEq : j.val % p = q := by
    have hdecomp := Nat.div_add_mod (j.val % p) q
    rw [hzmod, hqdiv] at hdecomp
    simpa [hqdiv] using hdecomp.symm
  have hjmod : j.val % 2 ^ (k + 1) = 2 ^ k := by
    simpa [p, q] using hzEq
  have hpLarge : 1 < p := by
    rw [hpEq]
    omega
  have himodplus : (i.val % p + 1) % p = q := by
    calc
      (i.val % p + 1) % p = (i.val + 1) % p := by
        simp [Nat.add_mod, Nat.mod_eq_of_lt hpLarge]
      _ = j.val % p := by rw [hij]
      _ = q := by simpa [p, q] using hjmod
  have hrlt : i.val % p < p := Nat.mod_lt _ (by dsimp [p]; exact Nat.two_pow_pos _)
  have hrsumle : i.val % p + 1 ≤ p := by omega
  have hrsumne : i.val % p + 1 ≠ p := by
    intro heq
    have hz : (i.val % p + 1) % p = 0 := by rw [heq, Nat.mod_self]
    rw [himodplus] at hz
    omega
  have hrsumlt : i.val % p + 1 < p := by omega
  rw [Nat.mod_eq_of_lt hrsumlt] at himodplus
  have himod : i.val % 2 ^ (k + 1) = 2 ^ k - 1 := by
    have hqpos' : 0 < q := hqpos
    simpa [p, q] using (show i.val % p = q - 1 by omega)
  have hval : i.val ^^^ (2 ^ (k + 1) - 1) = j.val := by
    rw [xor_boundary_succ i.val k himod]
    exact hij
  let d : Fin ℓ := ⟨k, hklt⟩
  refine ⟨d, ?_⟩
  apply Fin.ext
  simpa [ShiftLeg.xor, boundary, d] using hval

/-- The same boundary mask recovers the first endpoint from the second. -/
theorem boundary_xor_pair {ℓ : ℕ} {i j : Router.Word ℓ}
    (hij : i.val + 1 = j.val) :
    ∃ d : Fin ℓ,
      ShiftLeg.xor i (boundary d) = j ∧ ShiftLeg.xor j (boundary d) = i := by
  obtain ⟨d, hd⟩ := exists_boundary_xor i j hij
  refine ⟨d, hd, ?_⟩
  calc
    ShiftLeg.xor j (boundary d) =
        ShiftLeg.xor (ShiftLeg.xor i (boundary d)) (boundary d) := by rw [hd]
    _ = i := ShiftLeg.cancel i (boundary d)

end SuperlinearMcsp.BoundaryMasks
