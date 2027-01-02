/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import SuperlinearMcsp.SignedPackingMessages

/-!
# Bit views and decoding for signed-packing protocols

This module provides the finite-coordinate views used by the two placements.
The views are chosen as equivalences by cardinality, so they preserve equality
of complete input strings without committing to a particular bit order.
-/

namespace SuperlinearMcsp.SignedPacking

noncomputable section

abbrev Bits := PairProtocol.Bits

def bitsSplitBy (m q : ℕ) (h : q ≤ m) : Bits m ≃ Bits q × Bits (m - q) :=
  (Fintype.equivOfCardEq (by
    simp [Bits, Nat.add_sub_of_le h])).trans (bitsSplitEquiv q (m - q))

def bitsVectorIndexEquiv (t w : ℕ) : Bits (w * t) ≃ (Fin t → Fin (2 ^ w)) :=
  let e : Bits (w * t) ≃ Bits (t * w) :=
    Fintype.equivOfCardEq (by simp [Bits, Nat.mul_comm])
  e.trans ((bitsBlocksEquiv t w).trans
    (Equiv.piCongrRight fun _ => bitsIndexEquiv w))

def bitsInputView (a t w : ℕ) (h : w * t ≤ a) :
    Bits a ≃ (Fin t → Fin (2 ^ w)) × Bits (a - w * t) :=
  (bitsSplitBy a (w * t) h).trans
    (Equiv.prodCongr (bitsVectorIndexEquiv t w) (Equiv.refl _))

def bitsPairView (m n k : ℕ) (h : n + k = m) : Bits m ≃ Bits n × Bits k :=
  (Fintype.equivOfCardEq (by simp [Bits, h])).trans (bitsSplitEquiv n k)

noncomputable def decodeEmbedding {α β : Type*} [DecidableEq β]
    (e : α ↪ β) (y : β) : Option α := by
  classical
  exact if h : y ∈ Set.range e then some (Classical.choose h) else none

theorem decodeEmbedding_apply {α β : Type*} [DecidableEq β]
    (e : α ↪ β) (x : α) : decodeEmbedding e (e x) = some x := by
  classical
  unfold decodeEmbedding
  have hx : e x ∈ Set.range e := ⟨x, rfl⟩
  simp only [dite_eq_left hx]
  congr 1
  exact e.injective (Classical.choose_spec hx)

theorem sum_decodeEmbedding {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [AddCommMonoid R] (e : α ↪ β) (f : α → R) :
    (∑ y, (decodeEmbedding e y).elim 0 f) = ∑ x, f x := by
  classical
  let g : β → R := fun y => (decodeEmbedding e y).elim 0 f
  let im : Finset β := Finset.univ.image e
  have hzero : ∀ y ∈ Finset.univ, y ∉ im → g y = 0 := by
    classical
    intro y hy hnot
    have hnotRange : y ∉ Set.range e := by
      intro hr
      rcases hr with ⟨x, hx⟩
      apply hnot
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩
    change ¬ ∃ x, e x = y at hnotRange
    simp [g, decodeEmbedding, hnotRange]
  calc
    (∑ y, (decodeEmbedding e y).elim 0 f) = ∑ y ∈ im, g y := by
      symm
      exact Finset.sum_subset (by simp [im]) hzero
    _ = ∑ x ∈ (Finset.univ : Finset α), g (e x) := by
      exact Finset.sum_image e.injective.injOn
    _ = ∑ x, f x := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [g, decodeEmbedding_apply]

theorem sum_decodeEmbedding_mul {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [CommSemiring R] (e : α ↪ β) (f g : α → R) :
    (∑ y, (decodeEmbedding e y).elim 0 f * (decodeEmbedding e y).elim 0 g) =
      ∑ x, f x * g x := by
  classical
  calc
    (∑ y, (decodeEmbedding e y).elim 0 f * (decodeEmbedding e y).elim 0 g) =
        ∑ y, (decodeEmbedding e y).elim 0 (fun x => f x * g x) := by
          apply Finset.sum_congr rfl
          intro y hy
          cases decodeEmbedding e y <;> simp
    _ = ∑ x, f x * g x := sum_decodeEmbedding e (fun x => f x * g x)

def patternMemberEquiv {t : ℕ} (J : Finset (Fin t)) : Fin J.card ≃ ↥J :=
  (finCongr (by simp : J.card = Fintype.card ↥J)).trans (Fintype.equivFin (↥J)).symm

def patternMember {t : ℕ} (J : Finset (Fin t)) (p : Fin J.card) : Fin t :=
  (patternMemberEquiv J p).val

theorem patternMember_mem {t : ℕ} (J : Finset (Fin t)) (p : Fin J.card) :
    patternMember J p ∈ J := (patternMemberEquiv J p).property

def patternNonmemberEquiv {t : ℕ} (J : Finset (Fin t)) : Fin (t - J.card) ≃ ↥(Finset.univ \ J) :=
  (finCongr (by simp : t - J.card = Fintype.card ↥(Finset.univ \ J))).trans
    (Fintype.equivFin (↥(Finset.univ \ J))).symm

def patternNonmember {t : ℕ} (J : Finset (Fin t)) (p : Fin (t - J.card)) : Fin t :=
  (patternNonmemberEquiv J p).val

theorem patternNonmember_not_mem {t : ℕ} (J : Finset (Fin t)) (p : Fin (t - J.card)) :
    patternNonmember J p ∉ J := by
  have hp := (patternNonmemberEquiv J p).property
  exact (Finset.mem_sdiff.mp hp).2

theorem prod_patternMember {t : ℕ} (J : Finset (Fin t)) {R : Type*} [CommMonoid R]
    (f : Fin t → R) :
    (∏ p, f (patternMember J p)) = ∏ i ∈ J, f i := by
  calc
    (∏ p, f (patternMember J p)) = ∏ i : ↥J, f i.1 :=
      Fintype.prod_equiv (patternMemberEquiv J) _ _ (by intro p; rfl)
    _ = ∏ i ∈ J, f i := by simpa using Finset.prod_attach J f

theorem prod_patternNonmember {t : ℕ} (J : Finset (Fin t)) {R : Type*} [CommMonoid R]
    (f : Fin t → R) :
    (∏ p, f (patternNonmember J p)) = ∏ i ∈ Finset.univ \ J, f i := by
  calc
    (∏ p, f (patternNonmember J p)) =
        ∏ i : ↥(Finset.univ \ J), f i.1 :=
      Fintype.prod_equiv (patternNonmemberEquiv J) _ _ (by intro p; rfl)
    _ = ∏ i ∈ Finset.univ \ J, f i := by
      simpa using Finset.prod_attach (Finset.univ \ J) f

def erasedBlock (S : BlockLayer blockSetWidth) (x : Fin blockUniverseWidth)
    (hx : x ∈ S.1) : BlockLayer (blockSetWidth - 1) := by
  have hcard : S.1.card = blockSetWidth := (Finset.mem_powersetCard.mp S.2).2
  refine ⟨S.1.erase x, ?_⟩
  rw [Finset.mem_powersetCard]
  constructor
  · exact (Finset.erase_subset _ _).trans (by simp)
  · rw [Finset.card_erase_of_mem hx, hcard]

def insertedBlock (S : BlockLayer blockSetWidth) (x : Fin blockUniverseWidth)
    (hx : x ∉ S.1) : BlockLayer (blockSetWidth + 1) := by
  have hcard : S.1.card = blockSetWidth := (Finset.mem_powersetCard.mp S.2).2
  refine ⟨insert x S.1, ?_⟩
  rw [Finset.mem_powersetCard]
  constructor
  · intro y hy
    rcases Finset.mem_insert.mp hy with hy | hy
    · subst y
      simp
    · exact Finset.mem_univ _
  · rw [Finset.card_insert_of_notMem hx, hcard]

noncomputable def phiMessageEncoding (t : ℕ) :
    PhiMessageData t ↪ Bits (t * blockV - t) := Classical.choice (phi_message_code t)

noncomputable def psiMessageEncoding (t : ℕ) :
    PsiMessageData t ↪ Bits ((24 + blockV) * t - t) := Classical.choice (psi_message_code t)

theorem phiMessageDecodeEncode (t : ℕ) (d : PhiMessageData t) :
    decodeEmbedding (phiMessageEncoding t) (phiMessageEncoding t d) = some d :=
  decodeEmbedding_apply _ _

theorem psiMessageDecodeEncode (t : ℕ) (d : PsiMessageData t) :
    decodeEmbedding (psiMessageEncoding t) (psiMessageEncoding t d) = some d :=
  decodeEmbedding_apply _ _

def expectedPhiPayload (t : ℕ) (x : Fin t → Fin blockUniverseWidth)
    (S : Fin t → BlockLayer blockSetWidth) (code : Fin t → Fin (2 ^ blockV))
    (J : HighPattern t)
    (h : ∀ p : Fin J.1.card,
      x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1) :
    (Fin J.1.card → BlockLayer (blockSetWidth - 1)) ×
      (Fin (t - J.1.card) → RawBlockMessage) :=
  (fun p => erasedBlock (S (patternMember J.1 p)) (x (patternMember J.1 p)) (h p),
    fun q => (x (patternNonmember J.1 q), code (patternNonmember J.1 q)))

def expectedPhiData (t : ℕ) (x : Fin t → Fin blockUniverseWidth)
    (S : Fin t → BlockLayer blockSetWidth) (code : Fin t → Fin (2 ^ blockV))
    (J : HighPattern t)
    (h : ∀ p : Fin J.1.card,
      x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1) : PhiMessageData t :=
  ⟨J, expectedPhiPayload t x S code J h⟩

def phiStayYFactor {R : Type*} [CommRing R] (t : ℕ)
    (x : Fin t → Fin blockUniverseWidth) (S : Fin t → BlockLayer blockSetWidth)
    (code : Fin t → Fin (2 ^ blockV)) (d : PhiMessageData t) : R := by
  classical
  let J := d.1
  exact if h : ∀ p : Fin J.1.card,
      x (patternMember J.1 p) ∈ (S (patternMember J.1 p)).1 then
    if d.2 = expectedPhiPayload t x S code J h then
      ∏ p, SignedWire.sign (R := R) (x (patternMember J.1 p))
        (S (patternMember J.1 p)).1
    else 0
  else 0

def phiStayOFactor {R : Type*} [CommRing R] (t : ℕ)
    (z : Fin t → Fin blockUniverseWidth) (T : Fin t → BlockLayer blockSetWidth)
    (d : PhiMessageData t) : R := by
  classical
  let J := d.1
  exact
    (∏ p, if hz : z (patternMember J.1 p) ∈ (T (patternMember J.1 p)).1 then
      if d.2.1 p = erasedBlock (T (patternMember J.1 p))
          (z (patternMember J.1 p)) hz then
        SignedWire.sign (R := R) (z (patternMember J.1 p))
          (T (patternMember J.1 p)).1
      else 0
    else 0) *
    (∏ q, let raw := d.2.2 q
      SignedWire.negativeTerm (R := R) raw.1 (z (patternNonmember J.1 q))
        (blockSetEncoder raw.2) (T (patternNonmember J.1 q)).1)

def phiStayJProduct {R : Type*} [CommRing R] (t : ℕ)
    (x z : Fin t → Fin blockUniverseWidth)
    (S T : Fin t → BlockLayer blockSetWidth) (J : HighPattern t) : R :=
  (∏ p, SignedWire.positiveTerm (R := R) (x (patternMember J.1 p))
    (z (patternMember J.1 p)) (S (patternMember J.1 p)).1
    (T (patternMember J.1 p)).1) *
  (∏ q, SignedWire.negativeTerm (R := R) (x (patternNonmember J.1 q))
    (z (patternNonmember J.1 q)) (S (patternNonmember J.1 q)).1
    (T (patternNonmember J.1 q)).1)

theorem phiStay_positive_factor {R : Type*} [CommRing R]
    (x z : Fin blockUniverseWidth) (S T : BlockLayer blockSetWidth)
    (hx : x ∈ S.1) :
    SignedWire.sign (R := R) x S.1 *
      (if hz : z ∈ T.1 then
        if erasedBlock S x hx = erasedBlock T z hz then SignedWire.sign (R := R) z T.1 else 0
       else 0) = SignedWire.positiveTerm (R := R) x z S.1 T.1 := by
  classical
  by_cases hz : z ∈ T.1
  · by_cases he : S.1.erase x = T.1.erase z
    · have hlayer : erasedBlock S x hx = erasedBlock T z hz := by
        apply Subtype.ext
        exact he
      simp [SignedWire.positiveTerm, SignedWire.removed, hx, hz, he, hlayer]
    · have hlayer : erasedBlock S x hx ≠ erasedBlock T z hz := by
        intro h
        apply he
        exact congrArg Subtype.val h
      simp [SignedWire.positiveTerm, SignedWire.removed, hx, hz, he, hlayer]
  · simp [SignedWire.positiveTerm, SignedWire.removed, hx, hz]

end

end SuperlinearMcsp.SignedPacking
