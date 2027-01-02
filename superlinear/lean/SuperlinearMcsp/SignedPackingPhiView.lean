/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.BigOperators
import SuperlinearMcsp.SignedPackingPhi

namespace SuperlinearMcsp.SignedPacking

open scoped BigOperators

noncomputable def highStayX {R : Type*} [CommRing R] (a t : ℕ) (ha : 24 * t ≤ a) :
    Bits a → Bits (a - 24 * t) → Bits (24 * t) → R := fun x i k =>
  let xv := bitsInputView a t 24 ha x
  if (i, k) = (xv.2, (bitsVectorIndexEquiv t 24).symm xv.1) then 1 else 0

noncomputable def highStayY {R : Type*} [CommRing R] (b t : ℕ)
    (hb : blockV * t ≤ b)
    (hsplit : (t * blockV - t) + (b - blockV * t) = b - t) :
    Bits b → Bits (b - t) → Bits (24 * t) → R := fun s j k => by
  classical
  let sv := bitsInputView b t blockV hb s
  let kv := bitsVectorIndexEquiv t 24 k
  let jv := bitsPairView (b - t) (t * blockV - t) (b - blockV * t) hsplit j
  let S : Fin t → BlockLayer blockSetWidth := fun i => blockSetEncoder (sv.1 i)
  exact (decodeEmbedding (phiMessageEncoding t) jv.1).elim 0 fun d =>
    if jv.2 = sv.2 then
      phiStayYFactor t (fun i => (finCongr blockUniverseWidth_eq.symm) (kv i)) S sv.1 d else 0

noncomputable def highStayO {R : Type*} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b)
    (hsplit : (t * blockV - t) + (b - blockV * t) = b - t) :
    Bits a → Bits b → Bits (a - 24 * t) → Bits (b - t) → R := fun z s i j => by
  classical
  let zv := bitsInputView a t 24 ha z
  let sv := bitsInputView b t blockV hb s
  let jv := bitsPairView (b - t) (t * blockV - t) (b - blockV * t) hsplit j
  let T : Fin t → BlockLayer blockSetWidth := fun q => blockSetEncoder (sv.1 q)
  exact (decodeEmbedding (phiMessageEncoding t) jv.1).elim 0 fun d =>
    if i = zv.2 ∧ jv.2 = sv.2 then
      phiStayOFactor t (fun q => (finCongr blockUniverseWidth_eq.symm) (zv.1 q)) T d else 0

noncomputable def highStayTarget {R : Type*} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b)
    (x z : Bits a) (s u : Bits b) : R := by
  let xv := bitsInputView a t 24 ha x
  let sv := bitsInputView b t blockV hb s
  let zv := bitsInputView a t 24 ha z
  let uv := bitsInputView b t blockV hb u
  let xw : Fin t → Fin blockUniverseWidth := fun i =>
    (finCongr blockUniverseWidth_eq.symm) (xv.1 i)
  let zw : Fin t → Fin blockUniverseWidth := fun i =>
    (finCongr blockUniverseWidth_eq.symm) (zv.1 i)
  let S : Fin t → BlockLayer blockSetWidth := fun i => blockSetEncoder (sv.1 i)
  let T : Fin t → BlockLayer blockSetWidth := fun i => blockSetEncoder (uv.1 i)
  exact if xv.2 = zv.2 ∧ sv.2 = uv.2 then
    Phi
      (fun i => SignedWire.positiveTerm (xw i) (zw i) (S i).1 (T i).1)
      (fun i => SignedWire.negativeTerm (xw i) (zw i) (S i).1 (T i).1)
    else 0

theorem sum_delta_pair {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (a₀ : α) (b₀ : β) (f : α → β → R) :
    (∑ a, ∑ b, (if (a, b) = (a₀, b₀) then (1 : R) else 0) * f a b) = f a₀ b₀ := by
  classical
  have hinner (a : α) :
      (∑ b, (if a = a₀ ∧ b = b₀ then f a b else 0)) =
        if a = a₀ then f a₀ b₀ else 0 := by
    by_cases ha : a = a₀
    · subst a
      simp
    · simp [ha]
  calc
    (∑ a, ∑ b, (if (a, b) = (a₀, b₀) then (1 : R) else 0) * f a b) =
        ∑ a, ∑ b, (if a = a₀ ∧ b = b₀ then f a b else 0) := by
          apply Fintype.sum_congr
          intro a
          apply Fintype.sum_congr
          intro b
          by_cases h : a = a₀ ∧ b = b₀ <;> simp [h]
    _ = ∑ a, if a = a₀ then f a₀ b₀ else 0 := by
          apply Fintype.sum_congr
          exact hinner
    _ = f a₀ b₀ := by simp

theorem sum_two_point_filters {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (a b : α) (f g : R) :
    (∑ x, (if x = a then f else 0) * (if x = b then g else 0)) =
      if a = b then f * g else 0 := by
  classical
  by_cases h : a = b
  · subst b
    simp
  · have hz : ∀ x, (if x = a then f else 0) * (if x = b then g else 0) = 0 := by
      intro x
      by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all
    simp [h, hz]

theorem highStay_realizes {R : Type*} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b)
    (hsplit : (t * blockV - t) + (b - blockV * t) = b - t)
    (x z : Bits a) (s u : Bits b) :
    (∑ i, ∑ j, ∑ k,
      highStayX (R := R) a t ha x i k *
        highStayY (R := R) b t hb hsplit s j k *
        highStayO (R := R) a b t ha hb hsplit z u i j) =
      highStayTarget (R := R) a b t ha hb x z s u := by
  classical
  let xv := bitsInputView a t 24 ha x
  let sv := bitsInputView b t blockV hb s
  let zv := bitsInputView a t 24 ha z
  let uv := bitsInputView b t blockV hb u
  let S : Fin t → BlockLayer blockSetWidth := fun i => blockSetEncoder (sv.1 i)
  let T : Fin t → BlockLayer blockSetWidth := fun i => blockSetEncoder (uv.1 i)
  let xw : Fin t → Fin blockUniverseWidth := fun i =>
    (finCongr blockUniverseWidth_eq.symm) (xv.1 i)
  let zw : Fin t → Fin blockUniverseWidth := fun i =>
    (finCongr blockUniverseWidth_eq.symm) (zv.1 i)
  let k₀ : Bits (24 * t) := (bitsVectorIndexEquiv t 24).symm xv.1
  let i₀ : Bits (a - 24 * t) := xv.2
  let eJ := bitsPairView (b - t) (t * blockV - t) (b - blockV * t) hsplit
  let emb := phiMessageEncoding t
  let ydata : Bits (t * blockV - t) → R := fun m =>
    (decodeEmbedding emb m).elim 0 (fun d => phiStayYFactor (R := R) t xw S sv.1 d)
  let odata : Bits (t * blockV - t) → R := fun m =>
    (decodeEmbedding emb m).elim 0 (fun d => phiStayOFactor (R := R) t zw T d)
  have hcollapse (j : Bits (b - t)) :
      (∑ i, ∑ k,
        highStayX (R := R) a t ha x i k *
          highStayY (R := R) b t hb hsplit s j k *
          highStayO (R := R) a b t ha hb hsplit z u i j) =
        highStayY (R := R) b t hb hsplit s j k₀ *
          highStayO (R := R) a b t ha hb hsplit z u i₀ j := by
    simpa [highStayX, i₀, k₀, xv, mul_assoc] using
      (sum_delta_pair (α := Bits (a - 24 * t)) (β := Bits (24 * t))
        i₀ k₀ (fun i k =>
          highStayY (R := R) b t hb hsplit s j k *
            highStayO (R := R) a b t ha hb hsplit z u i j))
  have hjsum :
      (∑ j, highStayY (R := R) b t hb hsplit s j k₀ *
          highStayO (R := R) a b t ha hb hsplit z u i₀ j) =
        if xv.2 = zv.2 ∧ sv.2 = uv.2 then
          ∑ m, ydata m * odata m else 0 := by
    calc
      (∑ j, highStayY (R := R) b t hb hsplit s j k₀ *
          highStayO (R := R) a b t ha hb hsplit z u i₀ j) =
        ∑ p : Bits (t * blockV - t) × Bits (b - blockV * t),
          highStayY (R := R) b t hb hsplit s (eJ.symm p) k₀ *
            highStayO (R := R) a b t ha hb hsplit z u i₀ (eJ.symm p) := by
              exact Fintype.sum_equiv eJ _ _ (by intro j; simp [eJ])
      _ = ∑ m, ∑ r,
          highStayY (R := R) b t hb hsplit s (eJ.symm (m, r)) k₀ *
            highStayO (R := R) a b t ha hb hsplit z u i₀ (eJ.symm (m, r)) := by
              rw [Fintype.sum_prod_type]
      _ = if xv.2 = zv.2 ∧ sv.2 = uv.2 then ∑ m, ydata m * odata m else 0 := by
        have hY (m : Bits (t * blockV - t)) (r : Bits (b - blockV * t)) :
            highStayY (R := R) b t hb hsplit s (eJ.symm (m, r)) k₀ =
              if r = sv.2 then ydata m else 0 := by
          change
            (decodeEmbedding emb (eJ (eJ.symm (m, r))).1).elim 0
                (fun d => if (eJ (eJ.symm (m, r))).2 = sv.2 then
                  phiStayYFactor t
                    (fun i => (finCongr blockUniverseWidth_eq.symm)
                      ((bitsVectorIndexEquiv t 24 k₀) i)) S sv.1 d else 0) = _
          simp only [Equiv.apply_symm_apply]
          have hxw :
              (fun i => (finCongr blockUniverseWidth_eq.symm)
                ((bitsVectorIndexEquiv t 24 k₀) i)) = xw := by
            funext i
            simp [xw, k₀]
          by_cases hr : r = sv.2
          · simp only [hr, ite_true]
            rw [hxw]
          · simp only [hr]
            cases decodeEmbedding emb m <;> rfl
        have hO (m : Bits (t * blockV - t)) (r : Bits (b - blockV * t)) :
            highStayO (R := R) a b t ha hb hsplit z u i₀ (eJ.symm (m, r)) =
              if xv.2 = zv.2 ∧ r = uv.2 then odata m else 0 := by
          change
            (decodeEmbedding emb (eJ (eJ.symm (m, r))).1).elim 0
                (fun d => if i₀ = zv.2 ∧ (eJ (eJ.symm (m, r))).2 = uv.2 then
                  phiStayOFactor t zw T d else 0) = _
          simp only [Equiv.apply_symm_apply]
          by_cases hx : xv.2 = zv.2
          · by_cases hr : r = uv.2
            · simp only [i₀, hx, hr]
              change (decodeEmbedding emb m).elim 0
                  (fun d => phiStayOFactor t zw T d) =
                (decodeEmbedding emb m).elim 0
                  (fun d => phiStayOFactor t zw T d)
              rfl
            · simp only [i₀, hx, hr]
              cases decodeEmbedding emb m <;> rfl
          · by_cases hr : r = uv.2
            · simp only [i₀, hx, hr]
              cases decodeEmbedding emb m <;> rfl
            · simp only [i₀, hx, hr]
              cases decodeEmbedding emb m <;> rfl
        calc
          (∑ m, ∑ r,
              highStayY (R := R) b t hb hsplit s (eJ.symm (m, r)) k₀ *
                highStayO (R := R) a b t ha hb hsplit z u i₀ (eJ.symm (m, r))) =
            ∑ m, ∑ r, (if r = sv.2 then ydata m else 0) *
              (if xv.2 = zv.2 ∧ r = uv.2 then odata m else 0) := by
                apply Fintype.sum_congr
                intro m
                apply Fintype.sum_congr
                intro r
                rw [hY, hO]
          _ = ∑ m, if xv.2 = zv.2 ∧ sv.2 = uv.2 then ydata m * odata m else 0 := by
            apply Fintype.sum_congr
            intro m
            by_cases hx : xv.2 = zv.2
            · simpa [hx] using
                (sum_two_point_filters sv.2 uv.2 (ydata m) (odata m))
            · simp [hx]
          _ = if xv.2 = zv.2 ∧ sv.2 = uv.2 then ∑ m, ydata m * odata m else 0 := by
            by_cases h : xv.2 = zv.2 ∧ sv.2 = uv.2 <;> simp [h]
  calc
    (∑ i, ∑ j, ∑ k,
      highStayX (R := R) a t ha x i k *
        highStayY (R := R) b t hb hsplit s j k *
        highStayO (R := R) a b t ha hb hsplit z u i j) =
      ∑ j, ∑ i, ∑ k,
        highStayX (R := R) a t ha x i k *
          highStayY (R := R) b t hb hsplit s j k *
          highStayO (R := R) a b t ha hb hsplit z u i j := by
            exact Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun i j => ∑ k,
                highStayX (R := R) a t ha x i k *
                  highStayY (R := R) b t hb hsplit s j k *
                  highStayO (R := R) a b t ha hb hsplit z u i j)
    _ = ∑ j, highStayY (R := R) b t hb hsplit s j k₀ *
          highStayO (R := R) a b t ha hb hsplit z u i₀ j := by
        apply Fintype.sum_congr
        intro j
        exact hcollapse j
    _ = highStayTarget (R := R) a b t ha hb x z s u := by
      have hdata : ∑ m, ydata m * odata m =
          Phi (fun i => SignedWire.positiveTerm (xw i) (zw i) (S i).1 (T i).1)
            (fun i => SignedWire.negativeTerm (xw i) (zw i) (S i).1 (T i).1) := by
        calc
          (∑ m, ydata m * odata m) =
              ∑ d : PhiMessageData t,
                phiStayYFactor (R := R) t xw S sv.1 d *
                  phiStayOFactor (R := R) t zw T d := by
                    simpa [ydata, odata, emb] using
                      (sum_decodeEmbedding_mul emb
                        (fun d => phiStayYFactor (R := R) t xw S sv.1 d)
                        (fun d => phiStayOFactor (R := R) t zw T d))
          _ = Phi _ _ := by
            exact phiStay_data_sum_eq_phi t xw zw sv.1 S T (by intro i; rfl)
      rw [hjsum, hdata]
      simp [highStayTarget, xv, sv, zv, uv, S, T, xw, zw]

end SuperlinearMcsp.SignedPacking
