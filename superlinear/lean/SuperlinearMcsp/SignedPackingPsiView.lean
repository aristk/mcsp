/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import SuperlinearMcsp.SignedPackingPhiView

namespace SuperlinearMcsp.SignedPacking

open scoped BigOperators

noncomputable section

abbrev PsiPayload (t : ℕ) (J : LowPattern t) :=
  (Fin J.1.card → RawBlockMessage) ×
    (Fin (t - J.1.card) → BlockLayer (blockSetWidth + 1))

def expectedPsiPayload (t : ℕ) (x : Fin t → Fin blockUniverseWidth)
    (T : Fin t → BlockLayer blockSetWidth) (code : Fin t → Fin (2 ^ blockV))
    (J : LowPattern t)
    (h : ∀ q : Fin (t - J.1.card),
      x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1) : PsiPayload t J :=
  (fun p => (x (patternMember J.1 p), code (patternMember J.1 p)),
    fun q => insertedBlock (T (patternNonmember J.1 q))
      (x (patternNonmember J.1 q)) (h q))

def expectedPsiData (t : ℕ) (x : Fin t → Fin blockUniverseWidth)
    (T : Fin t → BlockLayer blockSetWidth) (code : Fin t → Fin (2 ^ blockV))
    (J : LowPattern t)
    (h : ∀ q : Fin (t - J.1.card),
      x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1) : PsiMessageData t :=
  ⟨J, expectedPsiPayload t x T code J h⟩

def psiMoveXFactor {R : Type*} [CommRing R] (t : ℕ)
    (x : Fin t → Fin blockUniverseWidth) (T : Fin t → BlockLayer blockSetWidth)
    (code : Fin t → Fin (2 ^ blockV)) (d : PsiMessageData t) : R := by
  classical
  let J := d.1
  exact if h : ∀ q : Fin (t - J.1.card),
      x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1 then
    if d.2 = expectedPsiPayload t x T code J h then
      ∏ q, SignedWire.sign (R := R) (x (patternNonmember J.1 q))
        (T (patternNonmember J.1 q)).1
    else 0
  else 0

def psiMoveYFactor {R : Type*} [CommRing R] (t : ℕ)
    (z : Fin t → Fin blockUniverseWidth) (S : Fin t → BlockLayer blockSetWidth)
    (d : PsiMessageData t) : R := by
  classical
  let J := d.1
  exact
    (∏ p, let raw := d.2.1 p
      SignedWire.positiveTerm (R := R) raw.1 (z (patternMember J.1 p))
        (S (patternMember J.1 p)).1 (blockSetEncoder raw.2)) *
    (∏ q, if hz : z (patternNonmember J.1 q) ∉
        (S (patternNonmember J.1 q)).1 then
      if d.2.2 q = insertedBlock (S (patternNonmember J.1 q))
          (z (patternNonmember J.1 q)) hz then
        SignedWire.sign (R := R) (z (patternNonmember J.1 q))
          (S (patternNonmember J.1 q)).1
      else 0 else 0)

def psiMoveJProduct {R : Type*} [CommRing R] (t : ℕ)
    (x z : Fin t → Fin blockUniverseWidth)
    (S T : Fin t → BlockLayer blockSetWidth) (J : LowPattern t) : R :=
  (∏ p, SignedWire.positiveTerm (R := R) (x (patternMember J.1 p))
    (z (patternMember J.1 p)) (S (patternMember J.1 p)).1
    (T (patternMember J.1 p)).1) *
  (∏ q, SignedWire.negativeTerm (R := R) (x (patternNonmember J.1 q))
    (z (patternNonmember J.1 q)) (S (patternNonmember J.1 q)).1
    (T (patternNonmember J.1 q)).1)

theorem psiMove_negative_factor {R : Type*} [CommRing R]
    (x z : Fin blockUniverseWidth) (S T : BlockLayer blockSetWidth)
    (hx : x ∉ T.1) :
    SignedWire.sign (R := R) x T.1 *
      (if hz : z ∉ S.1 then
        if insertedBlock T x hx = insertedBlock S z hz then
          SignedWire.sign (R := R) z S.1 else 0 else 0) =
      SignedWire.negativeTerm (R := R) x z S.1 T.1 := by
  classical
  by_cases hz : z ∉ S.1
  · by_cases he : insertedBlock T x hx = insertedBlock S z hz
    · have hsets : insert z S.1 = insert x T.1 := by
        have h := congrArg Subtype.val he
        exact h.symm
      calc
        SignedWire.sign (R := R) x T.1 *
            (if hz : z ∉ S.1 then
              if insertedBlock T x hx = insertedBlock S z hz then
                SignedWire.sign (R := R) z S.1 else 0 else 0) =
            SignedWire.sign (R := R) x T.1 * SignedWire.sign (R := R) z S.1 := by
              simp [hz, he]
        _ = SignedWire.sign (R := R) z S.1 * SignedWire.sign (R := R) x T.1 := by ring
        _ = SignedWire.negativeTerm (R := R) x z S.1 T.1 := by
              simp [SignedWire.negativeTerm, SignedWire.inserted, hx, hz, hsets]
    · have hsets : insert z S.1 ≠ insert x T.1 := by
        intro heq
        apply he
        apply Subtype.ext
        exact heq.symm
      calc
        SignedWire.sign (R := R) x T.1 *
            (if hz : z ∉ S.1 then
              if insertedBlock T x hx = insertedBlock S z hz then
                SignedWire.sign (R := R) z S.1 else 0 else 0) = 0 := by
              simp [hz, he]
        _ = SignedWire.negativeTerm (R := R) x z S.1 T.1 := by
              simp [SignedWire.negativeTerm, SignedWire.inserted, hx, hz, hsets]
  · simp [SignedWire.negativeTerm, SignedWire.inserted, hx, hz]

theorem psiMove_data_sum {R : Type*} [CommRing R] (t : ℕ)
    (x z : Fin t → Fin blockUniverseWidth)
    (code : Fin t → Fin (2 ^ blockV)) (S T : Fin t → BlockLayer blockSetWidth)
    (hT : ∀ i, T i = blockSetEncoder (code i)) :
    (∑ d : PsiMessageData t,
      psiMoveXFactor (R := R) t x T code d * psiMoveYFactor (R := R) t z S d) =
    ∑ J : LowPattern t,
      if _ : ∀ q : Fin (t - J.1.card),
        x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1 then
        psiMoveJProduct (R := R) t x z S T J else 0 := by
  classical
  rw [Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro J
  by_cases hout : ∀ q : Fin (t - J.1.card),
      x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1
  · let payload := expectedPsiPayload t x T code J hout
    calc
      (∑ a : PsiPayload t J,
        psiMoveXFactor (R := R) t x T code ⟨J, a⟩ *
          psiMoveYFactor (R := R) t z S ⟨J, a⟩) =
        psiMoveXFactor (R := R) t x T code ⟨J, payload⟩ *
          psiMoveYFactor (R := R) t z S ⟨J, payload⟩ := by
            apply Finset.sum_eq_single payload
            · intro a ha hne
              simp [psiMoveXFactor, hout, hne, payload]
            · simp [psiMoveXFactor, hout, payload]
      _ = psiMoveJProduct (R := R) t x z S T J := by
        have hx : psiMoveXFactor (R := R) t x T code ⟨J, payload⟩ =
            ∏ q, SignedWire.sign (R := R) (x (patternNonmember J.1 q))
              (T (patternNonmember J.1 q)).1 := by
          simp [psiMoveXFactor, hout, payload, expectedPsiPayload]
        have hy : psiMoveYFactor (R := R) t z S ⟨J, payload⟩ =
            (∏ p, SignedWire.positiveTerm (R := R)
              (x (patternMember J.1 p)) (z (patternMember J.1 p))
              (S (patternMember J.1 p)).1 (T (patternMember J.1 p)).1) *
            (∏ q, if hz : z (patternNonmember J.1 q) ∉
                (S (patternNonmember J.1 q)).1 then
              if insertedBlock (T (patternNonmember J.1 q))
                    (x (patternNonmember J.1 q)) (hout q) =
                  insertedBlock (S (patternNonmember J.1 q))
                    (z (patternNonmember J.1 q)) hz then
                SignedWire.sign (R := R) (z (patternNonmember J.1 q))
                  (S (patternNonmember J.1 q)).1 else 0 else 0) := by
          simp [psiMoveYFactor, payload, expectedPsiPayload, hT]
        rw [hx, hy]
        have hneg :
            (∏ q, SignedWire.sign (R := R) (x (patternNonmember J.1 q))
              (T (patternNonmember J.1 q)).1) *
              (∏ q, if hz : z (patternNonmember J.1 q) ∉
                  (S (patternNonmember J.1 q)).1 then
                if insertedBlock (T (patternNonmember J.1 q))
                      (x (patternNonmember J.1 q)) (hout q) =
                    insertedBlock (S (patternNonmember J.1 q))
                      (z (patternNonmember J.1 q)) hz then
                  SignedWire.sign (R := R) (z (patternNonmember J.1 q))
                    (S (patternNonmember J.1 q)).1 else 0 else 0) =
              ∏ q, SignedWire.negativeTerm (R := R)
                (x (patternNonmember J.1 q)) (z (patternNonmember J.1 q))
                (S (patternNonmember J.1 q)).1 (T (patternNonmember J.1 q)).1 := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro q hq
          exact psiMove_negative_factor
            (x (patternNonmember J.1 q)) (z (patternNonmember J.1 q))
            (S (patternNonmember J.1 q)) (T (patternNonmember J.1 q)) (hout q)
        calc
          (∏ q, SignedWire.sign (R := R) (x (patternNonmember J.1 q))
              (T (patternNonmember J.1 q)).1) *
              ((∏ p, SignedWire.positiveTerm (R := R)
                (x (patternMember J.1 p)) (z (patternMember J.1 p))
                (S (patternMember J.1 p)).1 (T (patternMember J.1 p)).1) *
              (∏ q, if hz : z (patternNonmember J.1 q) ∉
                  (S (patternNonmember J.1 q)).1 then
                if insertedBlock (T (patternNonmember J.1 q))
                      (x (patternNonmember J.1 q)) (hout q) =
                    insertedBlock (S (patternNonmember J.1 q))
                      (z (patternNonmember J.1 q)) hz then
                  SignedWire.sign (R := R) (z (patternNonmember J.1 q))
                    (S (patternNonmember J.1 q)).1 else 0 else 0)) =
              (∏ p, SignedWire.positiveTerm (R := R)
                (x (patternMember J.1 p)) (z (patternMember J.1 p))
                (S (patternMember J.1 p)).1 (T (patternMember J.1 p)).1) *
              (∏ q, SignedWire.negativeTerm (R := R)
                (x (patternNonmember J.1 q)) (z (patternNonmember J.1 q))
                (S (patternNonmember J.1 q)).1 (T (patternNonmember J.1 q)).1) := by
                calc
                  _ = (∏ p, SignedWire.positiveTerm (R := R)
                      (x (patternMember J.1 p)) (z (patternMember J.1 p))
                      (S (patternMember J.1 p)).1 (T (patternMember J.1 p)).1) *
                      ((∏ q, SignedWire.sign (R := R)
                        (x (patternNonmember J.1 q))
                        (T (patternNonmember J.1 q)).1) *
                      (∏ q, if hz : z (patternNonmember J.1 q) ∉
                          (S (patternNonmember J.1 q)).1 then
                        if insertedBlock (T (patternNonmember J.1 q))
                              (x (patternNonmember J.1 q)) (hout q) =
                            insertedBlock (S (patternNonmember J.1 q))
                              (z (patternNonmember J.1 q)) hz then
                          SignedWire.sign (R := R)
                            (z (patternNonmember J.1 q))
                            (S (patternNonmember J.1 q)).1 else 0 else 0)) := by ac_rfl
                  _ = (∏ p, SignedWire.positiveTerm (R := R)
                      (x (patternMember J.1 p)) (z (patternMember J.1 p))
                      (S (patternMember J.1 p)).1 (T (patternMember J.1 p)).1) *
                      (∏ q, SignedWire.negativeTerm (R := R)
                        (x (patternNonmember J.1 q)) (z (patternNonmember J.1 q))
                        (S (patternNonmember J.1 q)).1 (T (patternNonmember J.1 q)).1) := by
                          rw [hneg]
          _ = psiMoveJProduct (R := R) t x z S T J := by rfl
      _ = if h : ∀ q : Fin (t - J.1.card),
            x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1 then
            psiMoveJProduct (R := R) t x z S T J else 0 := by
          by_cases h : ∀ q : Fin (t - J.1.card),
              x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1
          · rw [dite_eq_left h]
          · exact False.elim (h hout)
  · have hsumzero :
        (∑ a : PsiPayload t J,
          psiMoveXFactor (R := R) t x T code ⟨J, a⟩ *
            psiMoveYFactor (R := R) t z S ⟨J, a⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      by_cases h : ∀ q : Fin (t - J.1.card),
          x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1
      · exact False.elim (hout h)
      · simp [psiMoveXFactor, h]
    by_cases h : ∀ q : Fin (t - J.1.card),
        x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1
    · exact False.elim (hout h)
    · rw [dite_eq_right h]
      exact hsumzero

theorem psiMoveJProduct_eq_patternTerm {R : Type*} [CommRing R] (t : ℕ)
    (x z : Fin t → Fin blockUniverseWidth)
    (S T : Fin t → BlockLayer blockSetWidth) (J : LowPattern t) :
    psiMoveJProduct (R := R) t x z S T J =
      patternTerm t
        (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
        (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1) J.1 := by
  dsimp [psiMoveJProduct, patternTerm]
  congr 1
  · exact prod_patternMember J.1
      (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
  · exact prod_patternNonmember J.1
      (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1)

theorem psi_eq_pattern_sum {R : Type*} [CommRing R] (t : ℕ)
    (P Q : Fin t → R) :
    Psi P Q = ∑ J : LowPattern t, patternTerm t P Q J.1 := by
  classical
  unfold Psi
  have hpowerset : (Finset.univ : Finset (Fin t)).powerset = Finset.univ := by
    ext J
    simp
  rw [hpowerset]
  let pred : Finset (Fin t) → Prop := fun J => ¬ 4 * t ≤ 5 * J.card
  let f : Finset (Fin t) → R := fun J =>
    (∏ i ∈ J, P i) * (∏ i ∈ Finset.univ \ J, Q i)
  calc
    (∑ J ∈ (Finset.univ : Finset (Finset (Fin t))),
        if 4 * t ≤ 5 * J.card then 0 else f J) =
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin t))),
          if pred J then f J else 0 := by
            apply Finset.sum_congr rfl
            intro J hJ
            by_cases h : 4 * t ≤ 5 * J.card <;> simp [pred, f, h]
    _ = ∑ J ∈ (Finset.univ.filter pred), f J := by
          symm
          exact Finset.sum_filter (s := (Finset.univ : Finset (Finset (Fin t))))
            (p := pred) f
    _ = ∑ J : LowPattern t, f J.1 := by
      simpa [pred] using
        (Finset.sum_subtype (s := (Finset.univ.filter pred))
          (fun J => by simp [pred]) f)
    _ = ∑ J : LowPattern t, patternTerm t P Q J.1 := by rfl

theorem psiMove_data_sum_eq_psi {R : Type*} [CommRing R] (t : ℕ)
    (x z : Fin t → Fin blockUniverseWidth)
    (code : Fin t → Fin (2 ^ blockV)) (S T : Fin t → BlockLayer blockSetWidth)
    (hT : ∀ i, T i = blockSetEncoder (code i)) :
    (∑ d : PsiMessageData t,
      psiMoveXFactor (R := R) t x T code d * psiMoveYFactor (R := R) t z S d) =
    Psi
      (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
      (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1) := by
  rw [psiMove_data_sum t x z code S T hT]
  calc
    (∑ J : LowPattern t,
        if h : ∀ q : Fin (t - J.1.card),
          x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1 then
          psiMoveJProduct (R := R) t x z S T J else 0) =
      ∑ J : LowPattern t,
        patternTerm t
          (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
          (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1) J.1 := by
            apply Fintype.sum_congr
            intro J
            by_cases hout : ∀ q : Fin (t - J.1.card),
                x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1
            · simp [hout, psiMoveJProduct_eq_patternTerm]
            · have hout' := hout
              push Not at hout'
              obtain ⟨q, hq⟩ := hout'
              have hzero :
                  SignedWire.negativeTerm (R := R) (x (patternNonmember J.1 q))
                    (z (patternNonmember J.1 q)) (S (patternNonmember J.1 q)).1
                    (T (patternNonmember J.1 q)).1 = 0 := by
                simp [SignedWire.negativeTerm, SignedWire.inserted, hq]
              have hprod :
                  (∏ q, SignedWire.negativeTerm (R := R)
                    (x (patternNonmember J.1 q)) (z (patternNonmember J.1 q))
                    (S (patternNonmember J.1 q)).1 (T (patternNonmember J.1 q)).1) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ q) hzero
              have hJzero : psiMoveJProduct (R := R) t x z S T J = 0 := by
                simp [psiMoveJProduct, hprod]
              rw [← psiMoveJProduct_eq_patternTerm]
              by_cases h : ∀ q : Fin (t - J.1.card),
                  x (patternNonmember J.1 q) ∉ (T (patternNonmember J.1 q)).1
              · exact False.elim (hout h)
              · rw [dite_eq_right h]
                exact hJzero.symm
    _ = Psi
      (fun i => SignedWire.positiveTerm (R := R) (x i) (z i) (S i).1 (T i).1)
      (fun i => SignedWire.negativeTerm (R := R) (x i) (z i) (S i).1 (T i).1) :=
        (psi_eq_pattern_sum t _ _).symm

end

end SuperlinearMcsp.SignedPacking
