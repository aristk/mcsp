/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import SuperlinearMcsp.PairProtocol
import SuperlinearMcsp.SignedPackingPsiView

namespace SuperlinearMcsp.SignedPacking

open scoped BigOperators

set_option maxRecDepth 8192

noncomputable section

def bitsTripleView (m n k total : ℕ) (h : m + n + k = total) :
    Bits total ≃ Bits m × Bits n × Bits k :=
  (bitsPairView total m (n + k) (by omega)).trans
    (Equiv.prodCongr (Equiv.refl _) (bitsPairView (n + k) n k rfl))

theorem psiMove_index_length (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b) :
    ((24 + blockV) * t - t) + (a - 24 * t) + (b - blockV * t) = a + b - t := by
  rw [Nat.add_mul]
  omega

def lowMoveX {R : Type*} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b)
    (hidx : ((24 + blockV) * t - t) + (a - 24 * t) + (b - blockV * t) = a + b - t)
    (x : Bits a) (u : Bits b) (i : Bits (a + b - t)) : R := by
  classical
  let xv := bitsInputView a t 24 ha x
  let uv := bitsInputView b t blockV hb u
  let view := bitsTripleView ((24 + blockV) * t - t) (a - 24 * t) (b - blockV * t)
    (a + b - t) hidx i
  let xb : Fin t → Fin blockUniverseWidth := fun q =>
    finCongr blockUniverseWidth_eq.symm (xv.1 q)
  let T : Fin t → BlockLayer blockSetWidth := fun q => blockSetEncoder (uv.1 q)
  exact if view.2 = (xv.2, uv.2) then
    (decodeEmbedding (psiMessageEncoding t) view.1).elim 0
      (psiMoveXFactor (R := R) t xb T uv.1)
    else 0

def lowMoveY {R : Type*} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b)
    (hidx : ((24 + blockV) * t - t) + (a - 24 * t) + (b - blockV * t) = a + b - t)
    (s : Bits b) (z : Bits a) (i : Bits (a + b - t)) : R := by
  classical
  let sv := bitsInputView b t blockV hb s
  let zv := bitsInputView a t 24 ha z
  let view := bitsTripleView ((24 + blockV) * t - t) (a - 24 * t) (b - blockV * t)
    (a + b - t) hidx i
  let zb : Fin t → Fin blockUniverseWidth := fun q =>
    finCongr blockUniverseWidth_eq.symm (zv.1 q)
  let S : Fin t → BlockLayer blockSetWidth := fun q => blockSetEncoder (sv.1 q)
  exact if view.2 = (zv.2, sv.2) then
    (decodeEmbedding (psiMessageEncoding t) view.1).elim 0
      (psiMoveYFactor (R := R) t zb S)
    else 0

def lowMoveTarget {R : Type*} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b)
    (x z : Bits a) (s u : Bits b) : R := by
  let xv := bitsInputView a t 24 ha x
  let zv := bitsInputView a t 24 ha z
  let sv := bitsInputView b t blockV hb s
  let uv := bitsInputView b t blockV hb u
  let xb : Fin t → Fin blockUniverseWidth := fun q =>
    finCongr blockUniverseWidth_eq.symm (xv.1 q)
  let zb : Fin t → Fin blockUniverseWidth := fun q =>
    finCongr blockUniverseWidth_eq.symm (zv.1 q)
  let S : Fin t → BlockLayer blockSetWidth := fun q => blockSetEncoder (sv.1 q)
  let T : Fin t → BlockLayer blockSetWidth := fun q => blockSetEncoder (uv.1 q)
  exact if xv.2 = zv.2 ∧ sv.2 = uv.2 then
    Psi
      (fun q => SignedWire.positiveTerm (R := R) (xb q) (zb q) (S q).1 (T q).1)
      (fun q => SignedWire.negativeTerm (R := R) (xb q) (zb q) (S q).1 (T q).1)
    else 0

theorem lowMove_realizes {R : Type*} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b)
    (hidx : ((24 + blockV) * t - t) + (a - 24 * t) + (b - blockV * t) = a + b - t)
    (x z : Bits a) (s u : Bits b) :
    (∑ i, lowMoveX (R := R) a b t ha hb hidx x u i *
      lowMoveY (R := R) a b t ha hb hidx s z i) =
      lowMoveTarget (R := R) a b t ha hb x z s u := by
  classical
  let xv := bitsInputView a t 24 ha x
  let zv := bitsInputView a t 24 ha z
  let sv := bitsInputView b t blockV hb s
  let uv := bitsInputView b t blockV hb u
  let e := bitsTripleView ((24 + blockV) * t - t) (a - 24 * t) (b - blockV * t)
    (a + b - t) hidx
  let xb : Fin t → Fin blockUniverseWidth := fun q =>
    finCongr blockUniverseWidth_eq.symm (xv.1 q)
  let zb : Fin t → Fin blockUniverseWidth := fun q =>
    finCongr blockUniverseWidth_eq.symm (zv.1 q)
  let S : Fin t → BlockLayer blockSetWidth := fun q => blockSetEncoder (sv.1 q)
  let T : Fin t → BlockLayer blockSetWidth := fun q => blockSetEncoder (uv.1 q)
  let emb := psiMessageEncoding t
  let xdata : Bits ((24 + blockV) * t - t) → R := fun m =>
    (decodeEmbedding emb m).elim 0 (psiMoveXFactor (R := R) t xb T uv.1)
  let ydata : Bits ((24 + blockV) * t - t) → R := fun m =>
    (decodeEmbedding emb m).elim 0 (psiMoveYFactor (R := R) t zb S)
  have hX (m : Bits ((24 + blockV) * t - t))
      (r : Bits (a - 24 * t) × Bits (b - blockV * t)) :
      lowMoveX (R := R) a b t ha hb hidx x u (e.symm (m, r)) =
        if r = (xv.2, uv.2) then xdata m else 0 := by
    simp [lowMoveX, e, xv, uv, xb, T, xdata, emb]
  have hY (m : Bits ((24 + blockV) * t - t))
      (r : Bits (a - 24 * t) × Bits (b - blockV * t)) :
      lowMoveY (R := R) a b t ha hb hidx s z (e.symm (m, r)) =
        if r = (zv.2, sv.2) then ydata m else 0 := by
    simp [lowMoveY, e, zv, sv, zb, S, ydata, emb]
  calc
    (∑ i, lowMoveX (R := R) a b t ha hb hidx x u i *
      lowMoveY (R := R) a b t ha hb hidx s z i) =
        ∑ p : Bits ((24 + blockV) * t - t) ×
            (Bits (a - 24 * t) × Bits (b - blockV * t)),
          lowMoveX (R := R) a b t ha hb hidx x u (e.symm p) *
            lowMoveY (R := R) a b t ha hb hidx s z (e.symm p) := by
              exact Fintype.sum_equiv e _ _ (by intro i; simp [e])
    _ = ∑ m, ∑ r,
          (if r = (xv.2, uv.2) then xdata m else 0) *
            (if r = (zv.2, sv.2) then ydata m else 0) := by
              rw [Fintype.sum_prod_type]
              apply Fintype.sum_congr
              intro m
              apply Fintype.sum_congr
              intro r
              rw [hX, hY]
    _ = ∑ m, if (xv.2, uv.2) = (zv.2, sv.2) then xdata m * ydata m else 0 := by
          apply Fintype.sum_congr
          intro m
          exact sum_two_point_filters (xv.2, uv.2) (zv.2, sv.2) (xdata m) (ydata m)
    _ = if (xv.2, uv.2) = (zv.2, sv.2) then ∑ m, xdata m * ydata m else 0 := by
          by_cases h : (xv.2, uv.2) = (zv.2, sv.2) <;> simp [h]
    _ = if (xv.2, uv.2) = (zv.2, sv.2) then
          Psi
            (fun q => SignedWire.positiveTerm (R := R) (xb q) (zb q) (S q).1 (T q).1)
            (fun q => SignedWire.negativeTerm (R := R) (xb q) (zb q) (S q).1 (T q).1)
        else 0 := by
          have hdata : (∑ m, xdata m * ydata m) =
              Psi
                (fun q => SignedWire.positiveTerm (R := R)
                  (xb q) (zb q) (S q).1 (T q).1)
                (fun q => SignedWire.negativeTerm (R := R)
                  (xb q) (zb q) (S q).1 (T q).1) := by
            calc
              (∑ m, xdata m * ydata m) =
                  ∑ d : PsiMessageData t,
                    psiMoveXFactor (R := R) t xb T uv.1 d *
                      psiMoveYFactor (R := R) t zb S d := by
                        simpa [xdata, ydata, emb] using
                          (sum_decodeEmbedding_mul emb
                            (psiMoveXFactor (R := R) t xb T uv.1)
                            (psiMoveYFactor (R := R) t zb S))
              _ = Psi
                    (fun q => SignedWire.positiveTerm (R := R)
                      (xb q) (zb q) (S q).1 (T q).1)
                    (fun q => SignedWire.negativeTerm (R := R)
                      (xb q) (zb q) (S q).1 (T q).1) :=
                      psiMove_data_sum_eq_psi t xb zb uv.1 S T (by intro q; rfl)
          simp only [hdata]
    _ = lowMoveTarget (R := R) a b t ha hb x z s u := by
          change
            (if (xv.2, uv.2) = (zv.2, sv.2) then
              Psi
                (fun q => SignedWire.positiveTerm (R := R)
                  (xb q) (zb q) (S q).1 (T q).1)
                (fun q => SignedWire.negativeTerm (R := R)
                  (xb q) (zb q) (S q).1 (T q).1)
              else 0) =
            (if xv.2 = zv.2 ∧ sv.2 = uv.2 then
              Psi
                (fun q => SignedWire.positiveTerm (R := R)
                  (xb q) (zb q) (S q).1 (T q).1)
                (fun q => SignedWire.negativeTerm (R := R)
                  (xb q) (zb q) (S q).1 (T q).1)
              else 0)
          have hp : (xv.2, uv.2) = (zv.2, sv.2) ↔
              xv.2 = zv.2 ∧ sv.2 = uv.2 := by
            constructor
            · intro h
              exact ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩
            · rintro ⟨h₁, h₂⟩
              exact Prod.ext h₁ h₂.symm
          by_cases h : (xv.2, uv.2) = (zv.2, sv.2)
          · have hh := hp.mp h
            simp [hh]
          · have hh : ¬ (xv.2 = zv.2 ∧ sv.2 = uv.2) := fun hh => h (hp.mpr hh)
            simp [h, hh]

end

end SuperlinearMcsp.SignedPacking
