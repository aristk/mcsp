/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Appendix B: Acceptance probabilities of randomized circuits

For a circuit using `k` independent fair random bits, the acceptance probability
is the accepting count divided by `2 ^ k`, so probabilities correspond
injectively to counts.
-/

namespace SuperlinearMcsp.AppB

open Finset in
def accProb {k : ℕ} (P : (Fin k → Bool) → Prop) [DecidablePred P] : ℚ :=
  ((univ.filter P).card : ℚ) / 2 ^ k

open Finset in
theorem accProb_mul_pow {k : ℕ} (P : (Fin k → Bool) → Prop) [DecidablePred P] :
    accProb P * 2 ^ k = (univ.filter P).card := by
  unfold accProb
  exact div_mul_cancel₀ _ (pow_ne_zero k two_ne_zero)

open Finset in
theorem accProb_inj {k : ℕ} (P Q : (Fin k → Bool) → Prop) [DecidablePred P] [DecidablePred Q] :
    accProb P = accProb Q ↔ (univ.filter P).card = (univ.filter Q).card := by
  constructor
  · intro h
    have hmul : accProb P * 2 ^ k = accProb Q * 2 ^ k := congrArg (· * 2 ^ k) h
    rw [accProb_mul_pow, accProb_mul_pow] at hmul
    exact Nat.cast_injective hmul
  · intro h
    simp [accProb, h]

private theorem prob_injective (k : ℕ) : Function.Injective (fun a : ℕ => (a : ℚ) / 2 ^ k) := by
  intro a b h
  have hmul : ((a : ℚ) / 2 ^ k) * 2 ^ k = ((b : ℚ) / 2 ^ k) * 2 ^ k := congrArg (· * 2 ^ k) h
  rw [div_mul_cancel₀ _ (pow_ne_zero k two_ne_zero),
    div_mul_cancel₀ _ (pow_ne_zero k two_ne_zero)] at hmul
  exact Nat.cast_injective hmul

theorem prob_image_card (k : ℕ) (S : Finset ℕ) :
    (S.image (fun a : ℕ => (a : ℚ) / 2 ^ k)).card = S.card :=
  Finset.card_image_of_injective S (prob_injective k)

theorem prob_disjoint_iff (k : ℕ) (S T : Finset ℕ) :
    Disjoint (S.image (fun a : ℕ => (a : ℚ) / 2 ^ k)) (T.image (fun a : ℕ => (a : ℚ) / 2 ^ k)) ↔
      Disjoint S T := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  constructor
  · intro h a ha hb
    exact h ⟨a, ha, rfl⟩ ⟨a, hb, rfl⟩
  · rintro h _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact h ha (prob_injective k hab ▸ hb)

end SuperlinearMcsp.AppB
