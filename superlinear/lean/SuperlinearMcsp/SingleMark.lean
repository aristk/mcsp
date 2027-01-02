/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.DirectMatching
import SuperlinearMcsp.AppBWitnessMod2

/-!
# One subset size suffices for the parity error test
-/

noncomputable section

namespace SuperlinearMcsp.SingleMark

open Finset DirectMatching LookupRows
open scoped Classical

/-- Binomial coefficients at power-of-two indices read individual bits. -/
theorem digit (n j : ℕ) :
    (n.choose (2^j) : ZMod 2) = ((n / 2^j : ℕ) : ZMod 2) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← ih]
    rw [ZMod.natCast_eq_natCast_iff]
    have h : n.choose (2*2^j) ≡
        (n % 2).choose ((2*2^j)%2) * (n/2).choose ((2*2^j)/2) [MOD 2] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    simpa using h

/-- All but at most r of m records are good, where 2r divides m. -/
theorem count {m n j : ℕ} (hm : 2*2^j ∣ m) (hi : n ≤ m) (lo : m ≤ n + 2^j) :
    (1 : ZMod 2) + n.choose (2^j) = if n = m then 1 else 0 := by
  rw [digit]
  obtain ⟨q,hq⟩ := hm
  have hp := Nat.two_pow_pos j
  have he : m = (2*q)*2^j := hq.trans (by ring)
  have hc : ((2*q : ℕ) : ZMod 2) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _)
  split
  · subst n
    rw [he,Nat.mul_div_cancel _ hp,hc,add_zero]
  · have h1 : n / 2^j < 2*q := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    have h2 : 2*q ≤ n / 2^j + 1 := by
      rw [← Nat.add_div_right n hp, Nat.le_div_iff_mul_le hp]
      omega
    rw [add_comm, ← Nat.cast_succ, show (n/2^j).succ = 2*q by omega, hc]

variable {m q j : ℕ} {V : Type*}

def tally (b : ℕ) (p : Collector m q) (a d : Fin m → Fin m) (B C : Fin m → V) : ZMod 2 :=
  ∑ s ∈ (univ : Finset (Fin m)).powersetCard b,
    ∑ g : Guess m q, if accepts b p a d B C s g then 1 else 0

theorem tally_eq {b : ℕ} {p : Collector m q} (hp : Collects b p)
    (a d : Fin m → Fin m) (B C : Fin m → V) :
    tally b p a d B C = ((m - (errors a d B C).card).choose b : ZMod 2) := by
  let ok := (errors a d B C)ᶜ
  have hcard : ok.card = m - (errors a d B C).card := by
    simp [ok,card_compl]
  have hset : ((univ : Finset (Fin m)).powersetCard b).filter
      (fun s ↦ ∀ i ∈ s, good a d B C i) = ok.powersetCard b := by
    ext s
    rw [mem_filter, mem_powersetCard, mem_powersetCard, and_iff_right (subset_univ s)]
    simp only [ok, subset_iff, mem_compl, errors, mem_filter, mem_univ, true_and, not_not]
    exact and_comm
  unfold tally
  rw [← hcard, ← card_powersetCard, ← hset, ← sum_boole]
  apply sum_congr rfl
  intro s hs
  exact match_sum (ZMod 2) hp (mem_powersetCard.mp hs).2.le a d B C

theorem repair {p : Collector m q} (hm : 2*2^j ∣ m) (hp : Collects (2^j) p)
    (a d : Fin m → Fin m) (B C : Fin m → V) (A : ZMod 2)
    (perfect : errors a d B C = ∅ → A = 1)
    (support : 2^j < (errors a d B C).card → A = 0) :
    A * (1 + tally (2^j) p a d B C) = if errors a d B C = ∅ then 1 else 0 := by
  have hcard : (errors a d B C).card ≤ m := by
    simpa using card_le_univ (errors a d B C)
  by_cases h : errors a d B C = ∅
  · rw [ite_eq_left h, perfect h, one_mul, tally_eq hp, h, card_empty, Nat.sub_zero,
        count hm le_rfl (Nat.le_add_right _ _), ite_eq_left rfl]
  rw [ite_eq_right h]
  have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp h)
  by_cases hl : 2^j < (errors a d B C).card
  · rw [support hl, zero_mul]
  rw [tally_eq hp, count hm (Nat.sub_le _ _) (by omega), ite_eq_right (by omega), mul_zero]

end SuperlinearMcsp.SingleMark
