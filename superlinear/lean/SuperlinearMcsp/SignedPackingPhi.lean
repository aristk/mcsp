/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import SuperlinearMcsp.SignedPackingProtocol

namespace SuperlinearMcsp.SignedPacking

open scoped BigOperators

def patternTerm {R : Type*} [CommSemiring R] (t : ℕ)
    (P Q : Fin t → R) (J : Finset (Fin t)) : R :=
  (∏ i ∈ J, P i) * (∏ i ∈ Finset.univ \ J, Q i)

theorem phi_eq_pattern_sum {R : Type*} [CommRing R] (t : ℕ)
    (P Q : Fin t → R) :
    Phi P Q = ∑ J : HighPattern t, patternTerm t P Q J.1 := by
  classical
  unfold Phi
  have hpowerset : (Finset.univ : Finset (Fin t)).powerset = Finset.univ := by
    ext J
    simp
  rw [hpowerset]
  let pred : Finset (Fin t) → Prop := fun J => 4 * t ≤ 5 * J.card
  let f : Finset (Fin t) → R := fun J =>
    (∏ i ∈ J, P i) * (∏ i ∈ Finset.univ \ J, Q i)
  calc
    (∑ J ∈ (Finset.univ : Finset (Finset (Fin t))),
        if pred J then f J else 0) =
        ∑ J ∈ (Finset.univ.filter pred), f J := by
          simpa [pred, f] using
            (Finset.sum_filter (s := (Finset.univ : Finset (Finset (Fin t))))
              (p := pred) f).symm
    _ = ∑ J : HighPattern t, f J.1 := by
      simpa [pred] using
        (Finset.sum_subtype (s := (Finset.univ.filter pred))
          (fun J => by simp [pred]) f)
    _ = ∑ J : HighPattern t, patternTerm t P Q J.1 := by
      rfl

theorem phiStay_data_sum {R : Type*} [CommRing R] (t : ℕ)
    (x z : Fin t → Fin blockUniverseWidth)
    (code : Fin t → Fin (2 ^ blockV)) (S T : Fin t → BlockLayer blockSetWidth)
    (hS : ∀ i, S i = blockSetEncoder (code i)) :
    (∑ d : PhiMessageData t,
      phiStayYFactor (R := R) t x S code d * phiStayOFactor (R := R) t z T d) =
    ∑ J : HighPattern t,
      if _ : ∀ p : Fin J.1.card,
          x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1 then
        phiStayJProduct (R := R) t x z S T J
      else 0 := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro J hJ
  by_cases hm : ∀ p : Fin J.1.card,
      x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1
  · let payload := expectedPhiPayload t x S code J hm
    calc
      (∑ a : (Fin J.1.card → BlockLayer (blockSetWidth - 1)) ×
          (Fin (t - J.1.card) → RawBlockMessage),
        phiStayYFactor (R := R) t x S code ⟨J, a⟩ *
          phiStayOFactor (R := R) t z T ⟨J, a⟩) =
        phiStayYFactor (R := R) t x S code ⟨J, payload⟩ *
          phiStayOFactor (R := R) t z T ⟨J, payload⟩ := by
            apply Finset.sum_eq_single payload
            · intro a ha hne
              simp [phiStayYFactor, hm, hne, payload]
            · simp [phiStayYFactor, hm, payload]
      _ = phiStayJProduct (R := R) t x z S T J := by
        have hy : phiStayYFactor (R := R) t x S code ⟨J, payload⟩ =
            ∏ p, SignedWire.sign (R := R) (x (patternMember J.1 p))
              (S (patternMember J.1 p)).1 := by
          simp [phiStayYFactor, hm, payload, expectedPhiPayload]
        have ho : phiStayOFactor (R := R) t z T ⟨J, payload⟩ =
            (∏ p, if hz : z (patternMember J.1 p) ∈
                (T (patternMember J.1 p)).1 then
              if erasedBlock (S (patternMember J.1 p))
                  (x (patternMember J.1 p)) (hm p) =
                  erasedBlock (T (patternMember J.1 p))
                    (z (patternMember J.1 p)) hz then
                SignedWire.sign (R := R) (z (patternMember J.1 p))
                  (T (patternMember J.1 p)).1 else 0 else 0) *
            (∏ q, SignedWire.negativeTerm (R := R)
              (x (patternNonmember J.1 q)) (z (patternNonmember J.1 q))
              (S (patternNonmember J.1 q)).1 (T (patternNonmember J.1 q)).1) := by
          simp [phiStayOFactor, payload, expectedPhiPayload, hS]
        rw [hy, ho]
        have hprod :
            (∏ p, SignedWire.sign (R := R) (x (patternMember J.1 p))
              (S (patternMember J.1 p)).1) *
              (∏ p, if hz : z (patternMember J.1 p) ∈
                  (T (patternMember J.1 p)).1 then
                if erasedBlock (S (patternMember J.1 p))
                    (x (patternMember J.1 p)) (hm p) =
                    erasedBlock (T (patternMember J.1 p))
                      (z (patternMember J.1 p)) hz then
                  SignedWire.sign (R := R) (z (patternMember J.1 p))
                    (T (patternMember J.1 p)).1 else 0 else 0) =
              ∏ p, SignedWire.positiveTerm (R := R)
                (x (patternMember J.1 p)) (z (patternMember J.1 p))
                (S (patternMember J.1 p)).1 (T (patternMember J.1 p)).1 := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro p hp
          exact phiStay_positive_factor (x (patternMember J.1 p))
            (z (patternMember J.1 p)) (S (patternMember J.1 p))
            (T (patternMember J.1 p)) (hm p)
        rw [← mul_assoc, hprod]
        simp only [phiStayJProduct]
      _ = (if h : ∀ p : Fin J.1.card,
          x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1 then
        phiStayJProduct (R := R) t x z S T J else 0) := by simp [hm]
  · simp [phiStayYFactor, hm]

theorem phiStayJProduct_eq_patternTerm {R : Type*} [CommRing R] (t : ℕ)
    (x z : Fin t → Fin blockUniverseWidth)
    (S T : Fin t → BlockLayer blockSetWidth) (J : HighPattern t) :
    phiStayJProduct (R := R) t x z S T J =
      patternTerm t
        (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
        (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1) J.1 := by
  dsimp [phiStayJProduct, patternTerm]
  congr 1
  · exact prod_patternMember J.1
      (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
  · exact prod_patternNonmember J.1
      (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1)

theorem phiStayJProduct_eq_zero_of_not_membership {R : Type*} [CommRing R]
    (t : ℕ) (x z : Fin t → Fin blockUniverseWidth)
    (S T : Fin t → BlockLayer blockSetWidth) (J : HighPattern t)
    (h : ¬ ∀ p : Fin J.1.card, x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1) :
    phiStayJProduct (R := R) t x z S T J = 0 := by
  classical
  push Not at h
  obtain ⟨p, hp⟩ := h
  have hzero :
      SignedWire.positiveTerm (R := R) (x (patternMember J.1 p))
        (z (patternMember J.1 p)) (S (patternMember J.1 p)).1
        (T (patternMember J.1 p)).1 = 0 := by
    simp [SignedWire.positiveTerm, SignedWire.removed, hp]
  have hprod :
      (∏ p : Fin J.1.card, SignedWire.positiveTerm (R := R) (x (patternMember J.1 p))
        (z (patternMember J.1 p)) (S (patternMember J.1 p)).1
        (T (patternMember J.1 p)).1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ p) hzero
  simp [phiStayJProduct, hprod]

theorem phiStay_data_sum_eq_phi {R : Type*} [CommRing R] (t : ℕ)
    (x z : Fin t → Fin blockUniverseWidth)
    (code : Fin t → Fin (2 ^ blockV)) (S T : Fin t → BlockLayer blockSetWidth)
    (hS : ∀ i, S i = blockSetEncoder (code i)) :
    (∑ d : PhiMessageData t,
      phiStayYFactor (R := R) t x S code d * phiStayOFactor (R := R) t z T d) =
    Phi
      (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
      (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1) := by
  rw [phiStay_data_sum t x z code S T hS]
  calc
    (∑ J : HighPattern t,
        if h : ∀ p : Fin J.1.card,
            x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1 then
          phiStayJProduct (R := R) t x z S T J else 0) =
        ∑ J : HighPattern t,
          patternTerm t
            (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
            (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1) J.1 := by
      apply Fintype.sum_congr
      intro J
      by_cases hm : ∀ p : Fin J.1.card,
          x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1
      · simp [hm, phiStayJProduct_eq_patternTerm]
      · have hz := phiStayJProduct_eq_zero_of_not_membership
          (R := R) t x z S T J hm
        have hterm : patternTerm t
            (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
            (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1)
            J.1 = 0 := by
          rw [← phiStayJProduct_eq_patternTerm]
          exact hz
        simp [hm, hterm]
    _ = Phi
        (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
        (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1) :=
          (phi_eq_pattern_sum t _ _).symm

end SuperlinearMcsp.SignedPacking
