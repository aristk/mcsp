/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ColumnScore

/-!
# Determining the shift and the placement by integer scores
-/

noncomputable section

namespace SuperlinearMcsp.Column

open Router RegularNetwork Shape Shape.Paint Color ColorCoordinates Energy GlobalDecompose GlobalPrice
open scoped Classical

variable {V E I X K T S : Type} {L p q g t n d m r b N B A v : ℕ}
  {z : T → Tape S L} {ok : T → Prop}

def points (w : ℕ) := ⌊(w:ℝ)^Price.beta⌋₊

theorem points_le {w : ℕ} (h : w ≤ B) : points w ≤ B^2 := by
  have hb : 0 < Price.beta := lt_trans (by norm_num) Price.parameters.1
  have h₁ : (points w:ℝ) ≤ (w:ℝ)^Price.beta := (roundedPower_bounds w).2
  have h₂ : (w:ℝ)^Price.beta ≤ (B:ℝ)^2 := by
    refine le_trans (Real.rpow_le_rpow (by positivity) (show (w:ℝ) ≤ B by exact_mod_cast h) hb.le) ?_
    by_cases hz : B = 0
    · simp [hz,Real.zero_rpow hb.ne']
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ B by omega))
      (by norm_num;exact Price.parameters.2.1.le)
  exact_mod_cast h₁.trans h₂

theorem stay_rounded (he : 2 ∣ d) (high : Bool) (a b v : ℕ) :
    (∑ c, roundedPower (channelWidth he false high a b v c)) = pairStayRounded high d a b v := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  cases high <;> rfl

theorem move_rounded (he : 2 ∣ d) (high : Bool) (a b v : ℕ) :
    (∑ c, roundedPower (channelWidth he true high a b v c)) = pairMoveRounded high d a b v := by
  have hc := Equiv.sum_comp (moveIndex he)
    (fun j ↦ roundedPower (SlotPrice.balancedWidth (across high a b v) (2*mStar d) j))
  refine hc.trans ?_
  cases high <;> rfl

theorem rounded_zero : roundedPower 0 = 0 := by
  have hb : 0 < Price.beta := lt_trans (by norm_num) Price.parameters.1
  simp [roundedPower,Real.zero_rpow hb.ne']

theorem stay_total {M U : Type} [Fintype M] [Fintype U] (W : StepData M U d) (he : 2 ∣ d) :
    (∑ i, roundedPower (W.raw he false i)) =
      stayRoundedTotal W.high d W.v W.mono W.diag W.left W.right := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,← add_assoc]
  unfold stayRoundedTotal
  apply congrArg (roundedSlotCost W.mono + roundedSlotCost W.diag + ·)
  rw [Fintype.sum_prod_type]
  simp only [StepData.raw,Sum.elim_inr,stay_rounded,pairStayRoundedTotal]

theorem move_total {M U : Type} [Fintype M] [Fintype U] (W : StepData M U d) (he : 2 ∣ d) :
    (∑ i, roundedPower (W.raw he true i)) =
      moveRoundedTotal W.high d W.v W.mono W.left W.right := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have hz : (∑ i, roundedPower (W.raw he true (.inr (.inl i)))) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rounded_zero
  rw [hz,zero_add]
  unfold moveRoundedTotal
  apply congrArg (roundedSlotCost W.mono + ·)
  rw [Fintype.sum_prod_type]
  simp only [StepData.raw,Sum.elim_inr,move_rounded,pairMoveRoundedTotal]

theorem choose_eq {p q : K → Prop} (hp : ∃ k, p k) (hq : ∃ k, q k)
    (he : ∀ i, p i ↔ q i) : hp.choose = hq.choose := by
  have h := funext (fun i ↦ propext (he i))
  subst q
  rfl

variable {G : Shape V E p d} {h : p = q + samples n} (C : G.Paint h)
  (u : q = g+t) (hd : 2^t = d) (a : Omega n) (move : Bool)
  {w : T → Width p E} {bits : T → Family.Decisions g d V}
  (hw : Layer z ok m w)
  (hb : ∀ c : PairKey (Group g V) d → PairKey (Group g V) d,
    Local z ok 1 (fun i x t ↦ bits t (step x (c i).1,(c i).2)))

def shiftCost (p q n m : ℕ) :=
  m + (pairCost p q n + samples n) + Fintype.card (Omega n)*Fintype.card (Omega n)

variable [Fintype E]

include hw in
theorem shift_score (hl : L ≤ q) (hc : Fintype.card (Group p E) ≤ N*2^L)
    (hB : ∀ t, ok t → ∀ i, w t i ≤ B) :
    ∃ B' : Score z (shiftCost p q n m) N (B^2), ∀ t, ok t →
      (B'.value t:ℝ) = crossFloorScore d (C.wires u hd) (w t) a := by
  let f (t : T) (i : Group p E) := if C.mixed a i then points (w t i) else 0
  have hh : Layer z ok (shiftCost p q n m) f := by
    have hu := (hw.pre id).pair (mix_local C a hl id)
    exact (hu.map (fun v ↦ if v.2 then points v.1 else 0)).mono (Nat.le_add_right _ _)
  obtain ⟨A,hA⟩ := Score.of_layer (hl.trans (by omega : q ≤ p)) hc hh (B := B^2) (by
    intro t ht i
    unfold f
    split
    · exact points_le (hB _ ht _)
    · exact Nat.zero_le _)
  refine ⟨A,fun t ht ↦ ?_⟩
  rw [hA t ht,Nat.cast_sum,crossFloorScore]
  simp only [cross_iff,f,Nat.cast_ite,Nat.cast_zero,roundedPower,points]

include hw in
theorem decide_shift (hl : L ≤ q) (hc : Fintype.card (Group p E) ≤ N*2^L)
    (hB : ∀ t, ok t → ∀ i, w t i ≤ B) :
    Decides z ok (shiftCost p q n m) N (B^2) (fun t ↦ C.best u hd (w t) = a) := by
  choose A hA using fun k ↦ shift_score C u hd k hw hl hc hB
  refine Decides.maximum (Nat.le_add_left _ _) A (fun t ↦ C.best u hd (w t)) ?_ a
  intro t t' ht ht' he
  apply choose_eq
  intro y
  refine and_congr_right_iff.mpr fun _ ↦ ?_
  apply forall_congr'
  intro k
  apply forall_congr'
  intro _
  rw [← hA k t ht,← hA y t ht,← hA k t' ht',← hA y t' ht']
  exact_mod_cast he k y

variable [Fintype V]

theorem fixed_total (w : Width p E) (bits : Family.Decisions g d V) (v : ℕ) (he : 2 ∣ d) :
    (∑ e, roundedPower (fixedWidth C u hd a move v he w bits e)) =
      ∑ i, roundedPower ((atLayout C u hd a v w bits).raw he move i) := by
  exact Equiv.sum_comp (frame (G.upper h) u hd move).reorder.symm
    (fun i ↦ roundedPower ((atLayout C u hd a v w bits).raw he move i))

include hw hb in
theorem placement_score (hl : L ≤ g) (hc : Fintype.card (Group g (StepBase V E d)) ≤ N*2^L)
    (he : 2 ∣ d) (hd₀ : 4 ≤ d) (hv : 24 ≤ v)
    (hB : ∀ t, ok t → ∀ i, 2*mStar d*w t i ≤ B) :
    ∃ B' : Score z (widthCost p q n d m) N (B^2), ∀ t, ok t →
      (B'.value t:ℝ) = ∑ i, roundedPower ((atLayout C u hd a v (w t) (bits t)).raw he move i) := by
  let f (t : T) := fixedWidth C u hd a move v he (w t) (bits t)
  have hh : Layer z ok (widthCost p q n d m) (fun t i ↦ points (f t i)) :=
    Local.map (width_local C u hd a move hw hb v he hl) points
  obtain ⟨A,hA⟩ := Score.of_layer hl hc hh (B := B^2) (by
    intro t ht i
    have hlim : ∀ e, w t e ≤ B/(2*mStar d) := fun e ↦
      (Nat.le_div_iff_mul_le (by unfold mStar; positivity)).mpr (by rw [mul_comm];exact hB _ ht _)
    have hlim' : (atLayout C u hd a v (w t) (bits t)).Limited (B/(2*mStar d)) :=
      ⟨fun _ ↦ hlim _,fun _ ↦ hlim _,fun _ _ ↦ hlim _,fun _ _ ↦ hlim _⟩
    exact points_le ((StepData.raw_bound _ hlim' hd₀ he hv move _).trans (Nat.mul_div_le _ _)))
  refine ⟨A,fun t ht ↦ ?_⟩
  rw [hA t ht,Nat.cast_sum,← fixed_total C u hd a move]
  rfl

include hw hb in
theorem decide_placement (hl : L ≤ g) (hc : Fintype.card (Group g (StepBase V E d)) ≤ N*2^L)
    (he : 2 ∣ d) (hd₀ : 4 ≤ d) (hv : 24 ≤ v) (hB : ∀ t, ok t → ∀ i, 2*mStar d*w t i ≤ B)
    (ha : ∀ t, ok t → C.best u hd (w t) = a) :
    Decides z ok (widthCost p q n d m) N (B^2)
      (fun t ↦ (C.stepData u hd (w t) v (bits t)).move = move) := by
  obtain ⟨l,h₁⟩ := placement_score C u hd a false hw hb hl hc he hd₀ hv hB
  obtain ⟨r,h₂⟩ := placement_score C u hd a true hw hb hl hc he hd₀ hv hB
  refine Decides.one (n := widthCost p q n d m) (by dsimp only [widthCost];omega) l r (fun x ↦ (!x) = move) ?_
  intro t ht
  have e : C.stepData u hd (w t) v (bits t) = atLayout C u hd a v (w t) (bits t) := by
    rw [stepData,ha t ht]
    rfl
  have hc := (h₁ t ht).trans (stay_total _ he)
  have hr := (h₂ t ht).trans (move_total _ he)
  rw [e,StepData.move,chooseStay,← hc,← hr]
  simp only [Nat.cast_le]

end SuperlinearMcsp.Column
