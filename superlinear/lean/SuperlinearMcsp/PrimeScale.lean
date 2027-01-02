/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Spectrum
import SuperlinearMcsp.WordRead
import SuperlinearMcsp.Growth

/-!
# An absolute word-width bound for the common prime in Appendix B

The earlier length affects the threshold for H. The coefficient in 4H+5
and the rounded machine word length are independent of that earlier length.
-/

namespace SuperlinearMcsp.PrimeScale

open Spectrum WordRead

variable {n H r G : ℕ}

theorem size_product (s : Samples) (hr : r ≤ 2 * G + 1) (hd : s.size ≤ n)
    (hcost : s.size * (G + 1) ≤ n * 2 ^ n) :
    r * s.no.card * s.yes.card ≤ 2 * (n * 2 ^ n) * n := by
  have hn : s.no.card ≤ s.size := Nat.le_add_left _ _
  have hy : s.yes.card ≤ s.size := Nat.le_add_right _ _
  calc
    _ ≤ 2 * (G + 1) * s.size * s.size :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) hn) hy
    _ = 2 * (s.size * (G + 1)) * s.size := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hcost) hd

theorem power_bound (hn : 20 * (n.log2 + 1) ≤ n) (hh : n ≤ H + 5 * n.log2) :
    2 * (n * 2 ^ n) * n ≤ 2 ^ (H + H / 2) := by
  have hn' : 0 < n := by omega
  have ht := ((Nat.log2_eq_iff hn'.ne').mp rfl).2.le
  calc
    _ ≤ 2 * (2 ^ (n.log2 + 1) * 2 ^ n) * 2 ^ (n.log2 + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)) ht
    _ = 2 ^ (1 + (n.log2 + 1 + n) + (n.log2 + 1)) := by
      simp only [Nat.pow_add, Nat.pow_one]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem combined {c : ℕ} (hH : 2 ≤ H) (hc : c ≤ 2 ^ H) {k : ℕ}
    (hk : k ≤ 2 ^ (H + H / 2)) : c + k ≤ 2 ^ (2 * H) := by
  have h := hc.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right H (H / 2)))
  calc
    _ ≤ 2 ^ (H + H / 2) + 2 ^ (H + H / 2) := Nat.add_le_add h hk
    _ = 2 ^ (H + H / 2 + 1) := by rw [Nat.pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

def wordIndex (H : ℕ) := (8 * H - 1).log2 + 1

theorem rounded (hH : 2 ≤ H) :
    4 * H + 5 < 8 * H ∧ 8 * H ≤ wordWidth (wordIndex H) ∧
      wordWidth (wordIndex H) < 16 * H := by
  have he := (Nat.log2_eq_iff (show 8 * H - 1 ≠ 0 by omega)).mp rfl
  unfold wordWidth wordIndex
  exact ⟨by omega, by omega, by rw [Nat.pow_succ]; omega⟩

/-- One prime separates both pairs of disjoint count sets. The local bounds
on the size of the verifier and the number of counts hold eventually in the
countersequence argument. The only parameter depending on the first samples
is the threshold N. -/
theorem eventual (s₀ : Samples) {r₀ : ℕ} (h₀ : Disjoint s₀.yes s₀.no) (hb₀ : s₀.Bounded r₀) :
    ∃ N : ℕ, ∀ n H r G : ℕ, ∀ s : Samples, N ≤ n → N ≤ H →
      n ≤ H + 5 * n.log2 → r ≤ 2 * G + 1 → s.size ≤ n → s.size * (G + 1) ≤ n * 2 ^ n →
      Disjoint s.yes s.no → s.Bounded r →
      ∃ p : ℕ, ∃ hp : Fact p.Prime, p ≤ 2 ^ (4 * H + 5) ∧ p < 2 ^ wordWidth (wordIndex H) ∧
        (∃ t₀ : Formula (ZMod p), @Represents p hp s₀ t₀) ∧
        (∃ t : Formula (ZMod p), @Represents p hp s t) := by
  obtain ⟨K, hK⟩ := Growth.polylog_absorbed 20 1 1 (by decide)
  refine ⟨max 2 (max (2 ^ K) (r₀ * s₀.no.card * s₀.yes.card)), ?_⟩
  intro n H r G s hn hH hh hr hd hcost ho hb
  have ht : 2 ≤ H := by omega
  have hn' : 0 < n := by omega
  have hscale := hK n.log2 ((Nat.le_log2 hn'.ne').mpr (by omega))
  rw [Nat.div_one, Nat.pow_one] at hscale
  have hnlog := hscale.trans ((Nat.le_log2 hn'.ne').mp le_rfl)
  have he := (size_product s hr hd hcost).trans (power_bound hnlog hh)
  have he₀ : r₀ * s₀.no.card * s₀.yes.card ≤ 2 ^ H :=
    le_trans (by omega : r₀ * s₀.no.card * s₀.yes.card ≤ H) (Nat.lt_two_pow_self (n := H)).le
  obtain ⟨p, hp, hb', both⟩ := simultaneous h₀ ho hb₀ hb (combined ht he₀ he)
  rw [show 2 * (2 * H) + 5 = 4 * H + 5 by omega] at hb'
  have hw := (rounded ht).1.trans_le (rounded ht).2.1
  exact ⟨p, hp, hb', hb'.trans_lt (Nat.pow_lt_pow_right (by decide) hw), both⟩

end SuperlinearMcsp.PrimeScale
