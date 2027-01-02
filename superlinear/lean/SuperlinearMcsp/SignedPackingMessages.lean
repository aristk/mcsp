/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import SuperlinearMcsp.SignedPackingBounds
import SuperlinearMcsp.PairProtocol

/-!
# Fixed-width message codes for the two signed-packing placements

Each message stores its P/Q pattern and the corresponding layer codes.  The
embedding into `Fin (2^k)` is a fixed-width code, so unused terminal bits are
zero padding by construction.
-/

namespace SuperlinearMcsp.SignedPacking

noncomputable section

set_option maxRecDepth 8192

def bitsIndexEquiv (n : ℕ) : PairProtocol.Bits n ≃ Fin (2 ^ n) :=
  Fintype.equivFinOfCardEq (by simp [PairProtocol.Bits])

def bitsSplitEquiv (m n : ℕ) : PairProtocol.Bits (m + n) ≃
    PairProtocol.Bits m × PairProtocol.Bits n :=
  Fintype.equivOfCardEq (by
    simp [PairProtocol.Bits, Nat.pow_add])

def bitsBlocksEquiv (t w : ℕ) : PairProtocol.Bits (t * w) ≃
    (Fin t → PairProtocol.Bits w) :=
  Fintype.equivOfCardEq (by
    simp [PairProtocol.Bits]
    rw [← Nat.pow_mul]
    congr 1
    exact Nat.mul_comm _ _)

def finiteAlphabetBitsCode {α : Type*} [Fintype α] (k : ℕ)
    (h : Fintype.card α ≤ 2 ^ k) : α ↪ PairProtocol.Bits k :=
  (finiteAlphabetCode k h).trans (bitsIndexEquiv k).symm.toEmbedding

abbrev PhiTermData (t p q : ℕ) :=
  BlockPattern t p × (Fin p → BlockLayer (blockSetWidth - 1)) ×
    (Fin q → RawBlockMessage)

abbrev PsiTermData (t p q : ℕ) :=
  BlockPattern t p × (Fin p → RawBlockMessage) ×
    (Fin q → BlockLayer (blockSetWidth + 1))

theorem phiTermData_card_le (t p q : ℕ) :
    Fintype.card (PhiTermData t p q) ≤
      2 ^ (t + (blockV - 10) * p + (blockV + 24) * q) := by
  have hpat : Fintype.card (BlockPattern t p) ≤ 2 ^ t := by
    rw [blockPattern_card]
    exact Nat.choose_le_two_pow t p
  have hp := Nat.pow_le_pow_left blockLayer_pred_card_le p
  have hraw : Fintype.card RawBlockMessage ≤ 2 ^ (blockV + 24) := by
    simpa [Nat.add_comm] using rawBlockMessage_card_le
  have hq := Nat.pow_le_pow_left hraw q
  calc
    Fintype.card (PhiTermData t p q) =
        Fintype.card (BlockPattern t p) *
          Fintype.card (BlockLayer (blockSetWidth - 1)) ^ p *
          Fintype.card RawBlockMessage ^ q := by
      simp only [PhiTermData, Fintype.card_prod, Fintype.card_pi_const]
      ring
    _ ≤ 2 ^ t * (2 ^ (blockV - 10)) ^ p * (2 ^ (blockV + 24)) ^ q := by
      exact Nat.mul_le_mul (Nat.mul_le_mul hpat hp) hq
    _ = 2 ^ (t + (blockV - 10) * p + (blockV + 24) * q) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]

theorem psiTermData_card_le (t p q : ℕ) :
    Fintype.card (PsiTermData t p q) ≤
      2 ^ (t + (24 + blockV) * p + (24 + blockV - 10) * q) := by
  have hpat : Fintype.card (BlockPattern t p) ≤ 2 ^ t := by
    rw [blockPattern_card]
    exact Nat.choose_le_two_pow t p
  have hp := Nat.pow_le_pow_left rawBlockMessage_card_le p
  have hq := Nat.pow_le_pow_left blockLayer_succ_card_le q
  calc
    Fintype.card (PsiTermData t p q) =
        Fintype.card (BlockPattern t p) * Fintype.card RawBlockMessage ^ p *
          Fintype.card (BlockLayer (blockSetWidth + 1)) ^ q := by
      simp only [PsiTermData, Fintype.card_prod, Fintype.card_pi_const]
      ring
    _ ≤ 2 ^ t * (2 ^ (24 + blockV)) ^ p * (2 ^ (24 + blockV - 10)) ^ q := by
      exact Nat.mul_le_mul (Nat.mul_le_mul hpat hp) hq
    _ = 2 ^ (t + (24 + blockV) * p + (24 + blockV - 10) * q) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]

theorem phi_term_message_code (t p q : ℕ) (hparts : p + q = t)
    (hphi : 4 * t ≤ 5 * p) :
    Nonempty (PhiTermData t p q ↪ Fin (2 ^ (t * blockV - t))) := by
  have hcost := phi_message_bit_bound t blockV p q blockV_lower hparts hphi
  have hpow : 2 ^ (t + (blockV - 10) * p + (blockV + 24) * q) ≤
      2 ^ (t * blockV - t) := Nat.pow_le_pow_right (by omega) hcost
  exact ⟨finiteAlphabetCode _ (phiTermData_card_le t p q |>.trans hpow)⟩

theorem psi_term_message_code (t p q : ℕ) (hparts : p + q = t)
    (hpsi : ¬ 4 * t ≤ 5 * p) :
    Nonempty (PsiTermData t p q ↪ Fin (2 ^ ((24 + blockV) * t - t))) := by
  have hcost := psi_message_bit_bound t blockV p q blockV_lower hparts hpsi
  have hpow : 2 ^ (t + (24 + blockV) * p + (24 + blockV - 10) * q) ≤
      2 ^ ((24 + blockV) * t - t) := Nat.pow_le_pow_right (by omega) hcost
  exact ⟨finiteAlphabetCode _ (psiTermData_card_le t p q |>.trans hpow)⟩

abbrev HighPattern (t : ℕ) :=
  {J : Finset (Fin t) // 4 * t ≤ 5 * J.card}

abbrev LowPattern (t : ℕ) :=
  {J : Finset (Fin t) // ¬ 4 * t ≤ 5 * J.card}

abbrev PhiMessageData (t : ℕ) :=
  Σ J : HighPattern t,
    (Fin J.1.card → BlockLayer (blockSetWidth - 1)) ×
      (Fin (t - J.1.card) → RawBlockMessage)

abbrev PsiMessageData (t : ℕ) :=
  Σ J : LowPattern t,
    (Fin J.1.card → RawBlockMessage) ×
      (Fin (t - J.1.card) → BlockLayer (blockSetWidth + 1))

theorem highPattern_card_le (t : ℕ) : Fintype.card (HighPattern t) ≤ 2 ^ t := by
  calc
    Fintype.card (HighPattern t) ≤ Fintype.card (Finset (Fin t)) :=
      Fintype.card_le_of_injective (fun J : HighPattern t => J.1)
        (fun _ _ h => Subtype.ext h)
    _ = 2 ^ t := by simp

theorem lowPattern_card_le (t : ℕ) : Fintype.card (LowPattern t) ≤ 2 ^ t := by
  calc
    Fintype.card (LowPattern t) ≤ Fintype.card (Finset (Fin t)) :=
      Fintype.card_le_of_injective (fun J : LowPattern t => J.1)
        (fun _ _ h => Subtype.ext h)
    _ = 2 ^ t := by simp

theorem phiMessageData_card_le (t : ℕ) :
    Fintype.card (PhiMessageData t) ≤ 2 ^ (t * blockV - t) := by
  have hPatterns := highPattern_card_le t
  have hPred := blockLayer_pred_card_le
  have hRaw : Fintype.card RawBlockMessage ≤ 2 ^ (blockV + 24) := by
    simpa [Nat.add_comm] using rawBlockMessage_card_le
  rw [Fintype.card_sigma]
  calc
    (∑ J : HighPattern t,
        Fintype.card ((Fin J.1.card → BlockLayer (blockSetWidth - 1)) ×
          (Fin (t - J.1.card) → RawBlockMessage))) ≤
      ∑ _J : HighPattern t, 2 ^ (t * blockV - 2 * t) := by
        apply Finset.sum_le_sum
        intro J hJ
        have hcard : J.1.card ≤ t := by
          calc
            J.1.card ≤ Finset.univ.card := Finset.card_le_card (by intro i hi; simp)
            _ = t := by simp
        have hparts : J.1.card + (t - J.1.card) = t := Nat.add_sub_of_le hcard
        have hcost := phi_message_bit_bound t blockV J.1.card (t - J.1.card)
          blockV_lower hparts J.2
        have hv : 24 ≤ blockV := blockV_lower
        have hbig : 2 * t ≤ t * blockV := by
          calc
            2 * t = t * 2 := by omega
            _ ≤ t * blockV := Nat.mul_le_mul_left t (by omega)
        have hcost' : t + (blockV - 10) * J.1.card +
            (blockV + 24) * (t - J.1.card) + t ≤ t * blockV := by
          calc
            t + (blockV - 10) * J.1.card + (blockV + 24) * (t - J.1.card) + t ≤
                (t * blockV - t) + t := Nat.add_le_add_right hcost t
            _ = t * blockV := Nat.sub_add_cancel (by omega)
        have hbits : (blockV - 10) * J.1.card + (blockV + 24) *
            (t - J.1.card) ≤ t * blockV - 2 * t := by
          apply Nat.le_sub_of_add_le
          omega
        calc
          Fintype.card ((Fin J.1.card → BlockLayer (blockSetWidth - 1)) ×
              (Fin (t - J.1.card) → RawBlockMessage)) =
            Fintype.card (BlockLayer (blockSetWidth - 1)) ^ J.1.card *
              Fintype.card RawBlockMessage ^ (t - J.1.card) := by
                simp only [Fintype.card_prod, Fintype.card_pi_const]
          _ ≤ (2 ^ (blockV - 10)) ^ J.1.card *
              (2 ^ (blockV + 24)) ^ (t - J.1.card) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hPred J.1.card)
              (Nat.pow_le_pow_left hRaw (t - J.1.card))
          _ = 2 ^ ((blockV - 10) * J.1.card +
              (blockV + 24) * (t - J.1.card)) := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
          _ ≤ 2 ^ (t * blockV - 2 * t) := Nat.pow_le_pow_right (by omega) hbits
    _ = Fintype.card (HighPattern t) * 2 ^ (t * blockV - 2 * t) := by simp
    _ ≤ 2 ^ t * 2 ^ (t * blockV - 2 * t) :=
      Nat.mul_le_mul_right _ hPatterns
    _ = 2 ^ (t * blockV - t) := by
      have hv : 24 ≤ blockV := blockV_lower
      have hbig : 2 * t ≤ t * blockV := by
        calc
          2 * t = t * 2 := by omega
          _ ≤ t * blockV := Nat.mul_le_mul_left t (by omega)
      calc
        2 ^ t * 2 ^ (t * blockV - 2 * t) = 2 ^ (t + (t * blockV - 2 * t)) := by
          rw [← pow_add]
        _ = 2 ^ (t * blockV - t) := by
          congr 1
          omega

theorem psiMessageData_card_le (t : ℕ) :
    Fintype.card (PsiMessageData t) ≤ 2 ^ ((24 + blockV) * t - t) := by
  have hPatterns := lowPattern_card_le t
  have hRaw := rawBlockMessage_card_le
  have hSucc := blockLayer_succ_card_le
  rw [Fintype.card_sigma]
  calc
    (∑ J : LowPattern t,
        Fintype.card ((Fin J.1.card → RawBlockMessage) ×
          (Fin (t - J.1.card) → BlockLayer (blockSetWidth + 1)))) ≤
      ∑ _J : LowPattern t, 2 ^ ((24 + blockV) * t - 2 * t) := by
        apply Finset.sum_le_sum
        intro J hJ
        have hcard : J.1.card ≤ t := by
          calc
            J.1.card ≤ Finset.univ.card := Finset.card_le_card (by intro i hi; simp)
            _ = t := by simp
        have hparts : J.1.card + (t - J.1.card) = t := Nat.add_sub_of_le hcard
        have hcost := psi_message_bit_bound t blockV J.1.card (t - J.1.card)
          blockV_lower hparts J.2
        have hv : 24 ≤ blockV := blockV_lower
        have hbig : 2 * t ≤ (24 + blockV) * t := by
          exact Nat.mul_le_mul_right t (by omega)
        have hcost' : t + (24 + blockV) * J.1.card +
            (24 + blockV - 10) * (t - J.1.card) + t ≤ (24 + blockV) * t := by
          calc
            t + (24 + blockV) * J.1.card +
                (24 + blockV - 10) * (t - J.1.card) + t ≤
                ((24 + blockV) * t - t) + t := Nat.add_le_add_right hcost t
            _ = (24 + blockV) * t := Nat.sub_add_cancel (by omega)
        have hbits : (24 + blockV) * J.1.card + (24 + blockV - 10) *
            (t - J.1.card) ≤ (24 + blockV) * t - 2 * t := by
          apply Nat.le_sub_of_add_le
          omega
        calc
          Fintype.card ((Fin J.1.card → RawBlockMessage) ×
              (Fin (t - J.1.card) → BlockLayer (blockSetWidth + 1))) =
            Fintype.card RawBlockMessage ^ J.1.card *
              Fintype.card (BlockLayer (blockSetWidth + 1)) ^ (t - J.1.card) := by
                simp only [Fintype.card_prod, Fintype.card_pi_const]
          _ ≤ (2 ^ (24 + blockV)) ^ J.1.card *
              (2 ^ (24 + blockV - 10)) ^ (t - J.1.card) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hRaw J.1.card)
              (Nat.pow_le_pow_left hSucc (t - J.1.card))
          _ = 2 ^ ((24 + blockV) * J.1.card + (24 + blockV - 10) *
              (t - J.1.card)) := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
          _ ≤ 2 ^ ((24 + blockV) * t - 2 * t) := Nat.pow_le_pow_right (by omega) hbits
    _ = Fintype.card (LowPattern t) * 2 ^ ((24 + blockV) * t - 2 * t) := by simp
    _ ≤ 2 ^ t * 2 ^ ((24 + blockV) * t - 2 * t) :=
      Nat.mul_le_mul_right _ hPatterns
    _ = 2 ^ ((24 + blockV) * t - t) := by
      rw [← pow_add]
      apply congrArg (fun e : ℕ => 2 ^ e)
      set B := (24 + blockV) * t
      have hB : 2 * t ≤ B := by
        dsimp [B]
        exact Nat.mul_le_mul_right t (by omega)
      change t + (B - 2 * t) = B - t
      omega

theorem phi_message_code (t : ℕ) :
    Nonempty (PhiMessageData t ↪ PairProtocol.Bits (t * blockV - t)) :=
  ⟨finiteAlphabetBitsCode _ (phiMessageData_card_le t)⟩

theorem psi_message_code (t : ℕ) :
    Nonempty (PsiMessageData t ↪ PairProtocol.Bits ((24 + blockV) * t - t)) :=
  ⟨finiteAlphabetBitsCode _ (psiMessageData_card_le t)⟩

end

end SuperlinearMcsp.SignedPacking
