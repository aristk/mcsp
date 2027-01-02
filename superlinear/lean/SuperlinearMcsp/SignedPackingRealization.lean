/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import SuperlinearMcsp.PairProtocol
import SuperlinearMcsp.SignedPackingMove

namespace SuperlinearMcsp.SignedPacking

open scoped BigOperators

set_option maxRecDepth 8192

noncomputable section

theorem sum_delta {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]
    (a : α) (f : α → R) :
    (∑ x, (if x = a then (1 : R) else 0) * f x) = f a := by
  classical
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp
  · intro x hx hne
    simp [hne]

theorem sum_bits_zero_constant {R : Type*} [CommSemiring R] (c : R) :
    (∑ _ : Bits 0, c) = c := by
  rw [Finset.sum_const]
  simp [Bits, PairProtocol.Bits]

theorem sum_two_deltas_with_unit {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R]
    (x : α) (s : β) (f : α → β → R) :
      (∑ i, ∑ j, ∑ _k : Bits 0,
      (if i = x then (1 : R) else 0) * (if j = s then (1 : R) else 0) * f i j) =
      f x s := by
  classical
  calc
    (∑ i, ∑ j, ∑ k : Bits 0,
      (if i = x then (1 : R) else 0) * (if j = s then (1 : R) else 0) * f i j) =
      ∑ i, ∑ j, (if i = x then (1 : R) else 0) *
        (if j = s then (1 : R) else 0) * f i j := by
          apply Fintype.sum_congr
          intro i
          apply Fintype.sum_congr
          intro j
          exact sum_bits_zero_constant _
    _ = ∑ i, (if i = x then (1 : R) else 0) * f i s := by
          apply Fintype.sum_congr
          intro i
          calc
            (∑ j, (if i = x then (1 : R) else 0) *
                (if j = s then (1 : R) else 0) * f i j) =
                (if i = x then (1 : R) else 0) *
                  ∑ j, (if j = s then (1 : R) else 0) * f i j := by
                    calc
                      (∑ j, (if i = x then (1 : R) else 0) *
                          (if j = s then (1 : R) else 0) * f i j) =
                          ∑ j, (if i = x then (1 : R) else 0) *
                            ((if j = s then (1 : R) else 0) * f i j) := by
                              apply Finset.sum_congr rfl
                              intro j hj
                              ring
                      _ = (if i = x then (1 : R) else 0) *
                          ∑ j, (if j = s then (1 : R) else 0) * f i j := by
                            rw [← Finset.mul_sum]
            _ = (if i = x then (1 : R) else 0) * f i s := by
                  rw [sum_delta s]
    _ = f x s := sum_delta x (fun i => f i s)

theorem prod_ite_eq_forall {α R : Type*} [Fintype α] [DecidableEq α]
    [CommSemiring R] (p : α → Prop) [DecidablePred p] :
    (∏ x, if p x then (1 : R) else 0) = if ∀ x, p x then 1 else 0 := by
  classical
  by_cases h : ∀ x, p x
  · simp [h]
  · have hnot := h
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    have hzero : (if p x then (1 : R) else 0) = 0 := by simp [hx]
    have hp : (∏ y, if p y then (1 : R) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ x) hzero
    simp [h, hp]

theorem signed_packing_sum_identity {R : Type*} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b)
    (x z : Bits a) (s u : Bits b) :
    highStayTarget (R := R) a b t ha hb x z s u +
      lowMoveTarget (R := R) a b t ha hb x z s u =
        if x = z ∧ s = u then 1 else 0 := by
  classical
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
  let tails : Prop := xv.2 = zv.2 ∧ sv.2 = uv.2
  let blocks : Prop := xb = zb ∧ S = T
  have hblocksView : blocks ↔ xv.1 = zv.1 ∧ sv.1 = uv.1 := by
    constructor
    · rintro ⟨hxb, hS⟩
      constructor
      · funext q
        exact (finCongr blockUniverseWidth_eq.symm).injective (congrFun hxb q)
      · funext q
        exact blockSetEncoder.injective (congrFun hS q)
    · rintro ⟨hx, hs⟩
      refine ⟨?_, ?_⟩
      · funext q
        exact congrArg (finCongr blockUniverseWidth_eq.symm) (congrFun hx q)
      · funext q
        exact congrArg blockSetEncoder (congrFun hs q)
  have hxview : x = z ↔ xv.1 = zv.1 ∧ xv.2 = zv.2 := by
    constructor
    · intro h
      have hp := congrArg (bitsInputView a t 24 ha) h
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨h₁, h₂⟩
      apply (bitsInputView a t 24 ha).injective
      exact Prod.ext h₁ h₂
  have hsview : s = u ↔ sv.1 = uv.1 ∧ sv.2 = uv.2 := by
    constructor
    · intro h
      have hp := congrArg (bitsInputView b t blockV hb) h
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨h₁, h₂⟩
      apply (bitsInputView b t blockV hb).injective
      exact Prod.ext h₁ h₂
  have hiff : (x = z ∧ s = u) ↔ tails ∧ blocks := by
    constructor
    · rintro ⟨hx, hs⟩
      have hx' := hxview.mp hx
      have hs' := hsview.mp hs
      exact ⟨⟨hx'.2, hs'.2⟩, hblocksView.mpr ⟨hx'.1, hs'.1⟩⟩
    · rintro ⟨ht, hbks⟩
      have hbks' := hblocksView.mp hbks
      exact ⟨hxview.mpr ⟨hbks'.1, ht.1⟩, hsview.mpr ⟨hbks'.2, ht.2⟩⟩
  have hprod :
      (∏ q, SignedWire.indicator (R := R) (xb q) (zb q) (S q).1 (T q).1) =
        if blocks then 1 else 0 := by
    by_cases h : blocks
    · have hall : ∀ q, xb q = zb q ∧ S q = T q := by
        intro q
        exact ⟨congrFun h.1 q, congrFun h.2 q⟩
      calc
        (∏ q, SignedWire.indicator (R := R) (xb q) (zb q) (S q).1 (T q).1) =
            ∏ q, (1 : R) := by
              apply Finset.prod_congr rfl
              intro q hq
              simp [SignedWire.indicator, hall q]
        _ = 1 := by simp
        _ = if blocks then 1 else 0 := by simp [h]
    · have hnot : ∃ q, ¬ (xb q = zb q ∧ S q = T q) := by
        by_contra hn
        apply h
        have hall : ∀ q, xb q = zb q ∧ S q = T q := by
          intro q
          by_contra hq
          exact hn ⟨q, hq⟩
        exact ⟨funext (fun q => (hall q).1), funext (fun q => (hall q).2)⟩
      obtain ⟨q, hq⟩ := hnot
      have hzero : SignedWire.indicator (R := R) (xb q) (zb q) (S q).1 (T q).1 = 0 := by
        simp [SignedWire.indicator, hq]
      have hp :
          (∏ q, SignedWire.indicator (R := R) (xb q) (zb q) (S q).1 (T q).1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ q) hzero
      have hfalse : ¬ blocks := h
      rw [ite_eq_right hfalse]
      exact hp
  by_cases ht : tails
  · have hraw :
        (bitsInputView a t 24 ha x).2 = (bitsInputView a t 24 ha z).2 ∧
          (bitsInputView b t blockV hb s).2 = (bitsInputView b t blockV hb u).2 := by
      simpa [tails, xv, zv, sv, uv] using ht
    have hfirst :
        highStayTarget (R := R) a b t ha hb x z s u +
          lowMoveTarget (R := R) a b t ha hb x z s u =
        Phi (fun q => SignedWire.positiveTerm (R := R)
          (xb q) (zb q) (S q).1 (T q).1)
          (fun q => SignedWire.negativeTerm (R := R)
            (xb q) (zb q) (S q).1 (T q).1) +
        Psi (fun q => SignedWire.positiveTerm (R := R)
          (xb q) (zb q) (S q).1 (T q).1)
          (fun q => SignedWire.negativeTerm (R := R)
            (xb q) (zb q) (S q).1 (T q).1) := by
      simp [highStayTarget, lowMoveTarget, xv, zv, sv, uv, xb, zb, S, T, hraw]
    calc
      highStayTarget (R := R) a b t ha hb x z s u +
          lowMoveTarget (R := R) a b t ha hb x z s u =
        Phi (fun q => SignedWire.positiveTerm (R := R)
          (xb q) (zb q) (S q).1 (T q).1)
          (fun q => SignedWire.negativeTerm (R := R)
            (xb q) (zb q) (S q).1 (T q).1) +
        Psi (fun q => SignedWire.positiveTerm (R := R)
          (xb q) (zb q) (S q).1 (T q).1)
          (fun q => SignedWire.negativeTerm (R := R)
            (xb q) (zb q) (S q).1 (T q).1) := hfirst
      _ = ∏ q, SignedWire.indicator (R := R) (xb q) (zb q) (S q).1 (T q).1 := by
          exact SignedPacking.signedWire_block_expansion (R := R) xb zb
            (fun q => (S q).1) (fun q => (T q).1)
      _ = if blocks then 1 else 0 := hprod
      _ = if tails ∧ blocks then 1 else 0 := by simp [ht]
      _ = if x = z ∧ s = u then 1 else 0 := by
          by_cases h : x = z ∧ s = u
          · have hh := hiff.mp h
            simp [h, hh]
          · have hh : ¬ (tails ∧ blocks) := fun hh => h (hiff.mpr hh)
            simp [h, hh]
  · have hraw : ¬ ((bitsInputView a t 24 ha x).2 =
        (bitsInputView a t 24 ha z).2 ∧
          (bitsInputView b t blockV hb s).2 = (bitsInputView b t blockV hb u).2) := by
      intro h
      apply ht
      simpa [tails, xv, zv, sv, uv] using h
    have hneq : ¬ (x = z ∧ s = u) := fun h => ht (hiff.mp h).1
    simp [highStayTarget, lowMoveTarget, hraw, hneq]

def protocolTerm {R : Type} [CommRing R] (a b t : ℕ)
    (ha : 24 * t ≤ a) (hb : blockV * t ≤ b) :
    Bool → PairProtocol.Value R a b := fun high x s z u =>
      if high then highStayTarget (R := R) a b t ha hb x z s u
      else lowMoveTarget (R := R) a b t ha hb x z s u

private theorem stay_cast {R : Type} [CommRing R] {a b v : ℕ} {h : Bool}
    {f : PairProtocol.Value R a b}
    {tx ty dr : ℕ} (hx : PairProtocol.toX h a b v = tx)
    (hy : PairProtocol.toY h a b v = ty) (hd : PairProtocol.direct h a b v = dr)
    (X : Bits a → Bits tx → Bits dr → R)
    (Y : Bits b → Bits ty → Bits dr → R)
    (O : Bits a → Bits b → Bits tx → Bits ty → R)
    (hsum : ∀ x s z u, (∑ i, ∑ j, ∑ k, X x i k * Y s j k * O z u i j) = f x s z u) :
    PairProtocol.Stay v h f := by
  subst hx; subst hy; subst hd
  refine ⟨X, Y, O, fun x s z u => ?_⟩
  exact hsum x s z u

private theorem move_cast {R : Type} [CommRing R] {a b v : ℕ} {h : Bool}
    {f : PairProtocol.Value R a b}
    {ac : ℕ} (hac : PairProtocol.across h a b v = ac)
    (X : Bits a → Bits b → Bits ac → R)
    (Y : Bits b → Bits a → Bits ac → R)
    (hsum : ∀ x s z u, (∑ i, X x u i * Y s z i) = f x s z u) :
    PairProtocol.Move v h f := by
  subst hac
  refine ⟨X, Y, fun x s z u => ?_⟩
  exact hsum x s z u

theorem protocol (R : Type) [CommRing R] : PairProtocol R blockV := by
  intro a b
  generalize ht : min a b / blockV = t
  have ha : 24 * t ≤ a :=
    (block_count_fits a b blockV t blockV_lower ht.symm).1
  have hb : blockV * t ≤ b := by
    rw [← ht]
    calc
      blockV * (min a b / blockV) = (min a b / blockV) * blockV := Nat.mul_comm _ _
      _ ≤ min a b := Nat.div_mul_le_self _ _
      _ ≤ b := Nat.min_le_right _ _
  have hidx : ((24 + blockV) * t - t) + (a - 24 * t) +
      (b - blockV * t) = a + b - t := psiMove_index_length a b t ha hb
  have hsplit : (t * blockV - t) + (b - blockV * t) = b - t := by
    have hv : 1 ≤ blockV := le_trans (by decide : 1 ≤ 24) blockV_lower
    have htB : t ≤ blockV * t := by
      simpa using Nat.mul_le_mul_right t hv
    rw [Nat.mul_comm t blockV]
    generalize blockV * t = u at hb htB ⊢
    omega
  let term := protocolTerm (R := R) a b t ha hb
  refine ⟨term, ?_, ?_, ?_⟩
  · intro x s z u
    simpa [term, protocolTerm] using
      (signed_packing_sum_identity (R := R) a b t ha hb x z s u)
  · intro high
    cases high
    · exact stay_cast (tx := a) (ty := b) (dr := 0) rfl rfl rfl
        (fun x i _ => by classical exact if i = x then (1 : R) else 0)
        (fun s j _ => by classical exact if j = s then (1 : R) else 0)
        (fun z u i j => term false i j z u)
        (fun x s z u => by
          classical
          exact sum_two_deltas_with_unit x s (fun i j => term false i j z u))
    · exact stay_cast (tx := a - 24 * t) (ty := b - t) (dr := 24 * t)
        (by simp [PairProtocol.toX, ht])
        (by simp [PairProtocol.toY, ht])
        (by simp [PairProtocol.direct, ht])
        (highStayX (R := R) a t ha)
        (highStayY (R := R) b t hb hsplit)
        (highStayO (R := R) a b t ha hb hsplit)
        (fun x s z u =>
          (highStay_realizes (R := R) a b t ha hb hsplit x z s u).trans
            (by simp [term, protocolTerm]))
  · intro high
    cases high
    · exact move_cast (ac := a + b - t)
        (by simp [PairProtocol.across, ht])
        (lowMoveX (R := R) a b t ha hb hidx)
        (lowMoveY (R := R) a b t ha hb hidx)
        (fun x s z u =>
          (lowMove_realizes (R := R) a b t ha hb hidx x z s u).trans
            (by simp [term, protocolTerm]))
    · exact move_cast (ac := a + b) rfl
        (fun x u i => by
          classical
          exact if i = (bitsPairView (a + b) a b rfl).symm (x, u)
            then (1 : R) else 0)
        (fun s z i => highStayTarget (R := R) a b t ha hb
          ((bitsPairView (a + b) a b rfl i).1) z s
          ((bitsPairView (a + b) a b rfl i).2))
        (fun x s z u => by
          classical
          let e := bitsPairView (a + b) a b rfl
          calc
            (∑ i, (if i = e.symm (x, u) then (1 : R) else 0) *
              highStayTarget (R := R) a b t ha hb (e i).1 z s (e i).2) =
                highStayTarget (R := R) a b t ha hb (e (e.symm (x, u))).1 z s
                  (e (e.symm (x, u))).2 :=
              sum_delta (e.symm (x, u))
                (fun i => highStayTarget (R := R) a b t ha hb (e i).1 z s (e i).2)
            _ = highStayTarget (R := R) a b t ha hb x z s u := by
              simp [e]
            _ = term true x s z u := by simp [term, protocolTerm])

end

end SuperlinearMcsp.SignedPacking
