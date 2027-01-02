/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWritePrefix
import SuperlinearMcsp.VMWriteAddresses

/-!
# One additional frame preserves all previous rows and packet data
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} {S : Spec D N M g k base frames W a f w c ro Inv}

def Old (D N g k base frames W : ℕ) (f : Control.Format) (w : Wiring) (q i : ℕ) :=
  i < 4 ∨ 16 ≤ i ∧ i < field D frames (q+1) 0 ∨
    indirectBase W N g base ≤ i ∧ i < indirectBase W N g base + q ∨
    externalBase W base ≤ i ∧ i < cursor N g k base W f w q ∨ base ≤ i

theorem cursor_step (hq : q < N*2^g) :
    cursor N g k base W f w (q+1) = cursor N g k base W f w q +
      Timeout.blocks k (externalBits w f q).length := by
  have hh : q < (externalBlockList N g k f w).length := by
    simpa [externalBlockList] using hq
  unfold cursor externalBlockPrefix
  rw [List.sum_take_succ _ q hh,← Nat.add_assoc]
  simp [externalBlockList]

theorem cursor_mono : Monotone (cursor N g k base W f w) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < N*2^g
  · rw [cursor_step hi]
    exact Nat.le_add_right _ _
  · have hh : (externalBlockList N g k f w).length ≤ i := by
      simpa [externalBlockList] using not_lt.mp hi
    unfold cursor externalBlockPrefix
    rw [List.take_of_length_le hh,List.take_of_length_le (hh.trans (Nat.le_succ _))]

theorem old_field (S : Spec D N M g k base frames W a f w c ro Inv)
    (hi : i < q) (hj : j ≤ D) :
    Old D N g k base frames W f w q (field D frames (i+1) j) := by
  have hn : D < 2 ^ Rank.shift D := Nat.lt_log2_self
  have hb := Nat.mul_le_mul_left (2 ^ Rank.shift D) (show i+1 ≤ q by omega)
  have := S.low
  have := S.frameStart_le_frames
  refine Or.inr (Or.inl ⟨?_,?_⟩)
  · unfold Rank.field
    omega
  · unfold Rank.field
    rw [Nat.mul_succ _ q]
    omega

theorem Prefix.extend (h : Prefix S q s) (hq : q < N*2^g)
    (he : ∀ i, i < localSize a → Old D N g k base frames W f w q i →
      s (wordOfNat (a-1) i) = t (wordOfNat (a-1) i))
    (hinv : Inv t) (ha : Countdown.Value t 11 (cursor N g k base W f w (q+1)))
    (hc : t (wordOfNat (a-1) (field D frames (q+1) 0)) =
      wordOfNat a (RankedLeaves.cached f (Evaluator.group (Rank.item w q).short
        (w.inputs (Rank.item w q)))))
    (hx : t (wordOfNat (a-1) (field D frames (q+1) 1)) =
      wordOfNat a (indirectBase W N g base + q))
    (hp : t (wordOfNat (a-1) (indirectBase W N g base + q)) =
      wordOfNat a (cursor N g k base W f w q))
    (ht : Slices.Tape t k (cursor N g k base W f w q) (externalBits w f q))
    (hs : ∀ j : Fin (D-1), t (wordOfNat (a-1) (field D frames (q+1) (j.val+2))) =
      wordOfNat a (ptr base w + S.idx q j)) : Prefix S (q+1) t := by
  have hl := (Setup.bounds S).1
  have hv : ∀ i < 4, ∀ n, Countdown.Value s i n → Countdown.Value t i n := by
    intro i hi n hn
    unfold Countdown.Value
    rw [← he i (by omega) (.inl hi)]
    exact hn
  have hframe (i : ℕ) (hi : i < q) (j : ℕ) (hj : j ≤ D) :=
    he _ (S.address (hi.trans hq) hj).2.2 (old_field S hi hj)
  refine ⟨hinv,hv _ (by decide) _ h.count,hv _ (by decide) _ h.lengths,
    hv _ (by decide) _ h.pointers,hv _ (by decide) _ h.buffer,ha,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have hu : base + w.shared.length ≤ localSize a := S.table_end.2.2.2.1
    rw [← he (base+i) (by omega) (.inr (.inr (.inr (.inr (by omega))))),h.sizes i hi]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [← hframe i hi 0 (Nat.zero_le _)]
      exact h.cache i hi
    · exact hc
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [← hframe i hi 1 S.dim_pos]
      exact h.ext i hi
    · exact hx
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [← he _ (S.line (hi.trans hq)).2.2 (.inr (.inr (.inl ⟨by omega,by omega⟩)))]
      exact h.indirect i hi
    · exact hp
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have h₀ := h.tape i hi
      refine ⟨h₀.fits,?_⟩
      intro j hj
      have hh := cursor_mono (k := k) (f := f) (w := w) (base := base) (W := W)
        (N := N) (g := g) (show i+1 ≤ q by omega)
      rw [cursor_step (hi.trans hq)] at hh
      have h₁ : externalBase W base ≤ cursor N g k base W f w i := Nat.le_add_right _ _
      rw [← he _ (by have := h₀.fits;omega : cursor N g k base W f w i+j < localSize a)
        (.inr (.inr (.inr (.inl ⟨by omega,by omega⟩))))]
      exact h₀.data j hj
    · exact ht
  · intro i hi j
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [← hframe i hi (j.val+2) (by omega)]
      exact h.shared i hi j
    · exact hs j

end SuperlinearMcsp.WordBlock.VM.Write
