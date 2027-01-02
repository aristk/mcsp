/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteTailPrefix

/-!
# Cache cells, external addresses and shared ports of a complete row
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment Code WordRead
open LaterScale PrimeScale VerifierSize PreparedInput IndexLanguage LayoutFit Accounting
open scoped Classical

variable {a D N M g k base frames W : ℕ}

theorem frameStore_preserves (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (p x : Expr) (s : Data a) (addr val rem extPtr row : ℕ)
    (hinv : Inv s) (h8 : Countdown.Value s 8 row)
    (h9 : Countdown.Value s 9 rem) (h11 : Countdown.Value s 11 extPtr)
    (hp : Gives ro s p addr) (hx : Gives ro s x val)
    (hloc : addr < localSize a) (hhigh : S.frameStart ≤ addr) :
    Inv (Expr.assign ro s p x) ∧ Countdown.Value (Expr.assign ro s p x) 8 row ∧
      Countdown.Value (Expr.assign ro s p x) 9 rem ∧
      Countdown.Value (Expr.assign ro s p x) 11 extPtr := by
  have hhighAddr : S.frameStart ≤ (wordOfNat (a-1) addr).val := by
    rw [word_val (hloc.trans_le (localSize_le a))]
    exact hhigh
  have hInv' : Inv (Function.update s (wordOfNat (a-1) addr) (wordOfNat a val)) :=
    inv_after_output_write f w c ro Inv S hinv
      (wordOfNat (a-1) addr) (wordOfNat a val) hhighAddr
  have htar : 16 ≤ addr := S.low.trans hhigh
  have h8' := value_update_ne (by omega) hloc (by omega) h8 (wordOfNat a val)
  have h9' := value_update_ne (by omega) hloc (by omega) h9 (wordOfNat a val)
  have h11' := value_update_ne (by omega) hloc (by omega) h11 (wordOfNat a val)
  rw [assigned_state hp hx hloc]
  exact ⟨hInv',h8',h9',h11'⟩

theorem store_keeps_at (p x : Expr) (ro s : Data a) (addr val j : ℕ)
    (hp : Gives ro s p addr) (hx : Gives ro s x val) (hloc : addr < localSize a)
    (hne : wordOfNat (a-1) j ≠ wordOfNat (a-1) addr) :
    (Expr.assign ro s p x) (wordOfNat (a-1) j) = s (wordOfNat (a-1) j) := by
  rw [assigned_state hp hx hloc, Function.update_of_ne hne]

theorem row_frame_word_ne (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (b : Fin N) (i : Fin (2^g)) (slot₁ slot₂ : ℕ)
    (h₁ : slot₁ ≤ D) (h₂ : slot₂ ≤ D) (hne : slot₁ ≠ slot₂) :
    wordOfNat (a-1) (Rank.field D frames (i.val+2^g*b.val+1) slot₁) ≠
      wordOfNat (a-1) (Rank.field D frames (i.val+2^g*b.val+1) slot₂) := by
  have hl := layout_bounds f w c ro Inv S
  have h₁local : Rank.field D frames (i.val+2^g*b.val+1) slot₁ < localSize a := by
    have hf := S.frame_bound b i slot₁ h₁
    exact hf.trans_le (by omega)
  have h₂local : Rank.field D frames (i.val+2^g*b.val+1) slot₂ < localSize a := by
    have hf := S.frame_bound b i slot₂ h₂
    exact hf.trans_le (by omega)
  intro he
  have hv := congrArg Fin.val he
  rw [word_val (by simpa [half] using h₁local.trans_le (localSize_le a)),
      word_val (by simpa [half] using h₂local.trans_le (localSize_le a))] at hv
  have hneq : Rank.field D frames (i.val+2^g*b.val+1) slot₁ ≠
      Rank.field D frames (i.val+2^g*b.val+1) slot₂ := by
    intro hf
    have := congrArg (fun z => z - (frames + 2^Rank.shift D * (i.val+2^g*b.val+1))) hf
    simp [Rank.field] at this
    omega
  exact hneq hv

theorem sharedPtrState_preserves (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (b : Fin N) (i : Fin (2^g)) (start : Data a) (U n ptrVal : ℕ)
    (hcost : ExprCostBound U c)
    (hstack : localSize a + U + 20 ≤ half a)
    (hinv : Inv start) (h8 : Countdown.Value start 8 i.val)
    (h9 : Countdown.Value start 9 n) (h11 : Countdown.Value start 11 ptrVal) :
    ∀ r, r ≤ D-1 → Inv (sharedPtrState D g frames c b ro start r) ∧
      Countdown.Value (sharedPtrState D g frames c b ro start r) 8 i.val ∧
      Countdown.Value (sharedPtrState D g frames c b ro start r) 9 n ∧
      Countdown.Value (sharedPtrState D g frames c b ro start r) 11 ptrVal := by
  intro r
  induction r with
  | zero =>
      intro _
      simpa [sharedPtrState] using ⟨hinv, h8, h9, h11⟩
  | succ r ih =>
      intro hr
      have hrl : r < D-1 := by omega
      have hprev := ih (by omega)
      let j : Fin (D-1) := ⟨r, hrl⟩
      let p := fieldExpr D frames (2^g*b.val) (r+2)
      let x := c.ptr b j
      have haddr := fieldExpr_gives f w c ro Inv S b i (r+2)
        (sharedPtrState D g frames c b ro start r) hprev.2.1 (by omega)
      have hval := S.ptr_value b i j (sharedPtrState D g frames c b ro start r)
        hprev.1 hprev.2.1
      have hlayout := layout_bounds f w c ro Inv S
      have hloc : Rank.field D frames (i.val + 2^g*b.val+1) (r+2) < localSize a := by
        have hfield := S.frame_bound b i (r+2) (by omega)
        have hind : indirectBase W N g base ≤ localSize a := by omega
        exact hfield.trans_le hind
      have hhigh : S.frameStart ≤ Rank.field D frames
          (i.val + 2^g*b.val+1) (r+2) := by
        rw [Rank.field]
        calc
          S.frameStart ≤ frames := S.frameStart_le_frames
          _ ≤ frames + (r+2) := Nat.le_add_right _ _
          _ ≤ frames + (r+2) + 2^Rank.shift D * (i.val + 2^g*b.val+1) :=
            Nat.le_add_right _ _
      have hdepthP : p.depth ≤ 3 := by
        simp [p, fieldExpr, Expr.depth, Expr.cell]
      have hdepthX : x.depth ≤ U := by
        exact (depth_le_cost x).trans (hcost.ptr b j)
      have hdx := Expr.depth_pos x
      have hU : 1 ≤ U := by omega
      have hdepth : Expr.assignDepth p x ≤ U+2 := by
        unfold Expr.assignDepth
        omega
      have hstackStore : localSize a + Expr.assignDepth p x ≤ half a := by omega
      have hstore : Effect (Expr.assignCode a p x) ro
          (sharedPtrState D g frames c b ro start r)
          (p.cost + x.cost + 3)
          (Expr.assign ro (sharedPtrState D g frames c b ro start r) p x) 1 :=
        Effect.write p x ro (sharedPtrState D g frames c b ro start r) hstackStore
      have heq : sharedPtrState D g frames c b ro start (r+1) =
          Expr.assign ro (sharedPtrState D g frames c b ro start r) p x := by
        simp [sharedPtrState, p, x, j, hrl]
      have hnextInv : Inv (sharedPtrState D g frames c b ro start (r+1)) := by
        rw [heq, assigned_state haddr hval hloc]
        have hhighAddr : S.frameStart ≤
            (wordOfNat (a-1) (Rank.field D frames (i.val+2^g*b.val+1) (r+2))).val := by
          rw [word_val (hloc.trans_le (localSize_le a))]
          exact hhigh
        exact inv_after_output_write f w c ro Inv S hprev.1
          (wordOfNat (a-1) (Rank.field D frames (i.val+2^g*b.val+1) (r+2)))
          (wordOfNat a (StreamStage.ptr base w + S.idx (i.val+2^g*b.val) j)) hhighAddr
      have hnext8 : Countdown.Value (sharedPtrState D g frames c b ro start (r+1)) 8 i.val := by
        have htarget : 16 ≤ Rank.field D frames (i.val+2^g*b.val+1) (r+2) :=
          S.low.trans hhigh
        have hne : 8 ≠ Rank.field D frames (i.val+2^g*b.val+1) (r+2) := by omega
        have hu := value_update_ne (by omega) hloc hne hprev.2.1
          (wordOfNat a (StreamStage.ptr base w + S.idx (i.val+2^g*b.val) j))
        rw [heq, assigned_state haddr hval hloc]
        exact hu
      have hnext9 : Countdown.Value (sharedPtrState D g frames c b ro start (r+1)) 9 n := by
        have hne : 9 ≠ Rank.field D frames (i.val+2^g*b.val+1) (r+2) := by
          have htarget : 16 ≤ Rank.field D frames (i.val+2^g*b.val+1) (r+2) :=
            S.low.trans hhigh
          omega
        have hu := value_update_ne (by omega) hloc hne hprev.2.2.1
          (wordOfNat a (StreamStage.ptr base w + S.idx (i.val+2^g*b.val) j))
        rw [heq, assigned_state haddr hval hloc]
        exact hu
      have hnext11 : Countdown.Value (sharedPtrState D g frames c b ro start (r+1)) 11 ptrVal := by
        have hne : 11 ≠ Rank.field D frames (i.val+2^g*b.val+1) (r+2) := by
          have htarget : 16 ≤ Rank.field D frames (i.val+2^g*b.val+1) (r+2) :=
            S.low.trans hhigh
          omega
        have hu := value_update_ne (by omega) hloc hne hprev.2.2.2
          (wordOfNat a (StreamStage.ptr base w + S.idx (i.val+2^g*b.val) j))
        rw [heq, assigned_state haddr hval hloc]
        exact hu
      exact ⟨hnextInv, hnext8, hnext9, hnext11⟩

theorem sharedPtr_prefix_effect (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (b : Fin N) (i : Fin (2^g)) (start : Data a) (U T n p : ℕ)
    (hcost : ExprCostBound U c)
    (hstack : localSize a + U + 20 ≤ half a)
    (hinv : Inv start) (h8 : Countdown.Value start 8 i.val)
    (h9 : Countdown.Value start 9 n) (h11 : Countdown.Value start 11 p)
    (suffix : Fragment a) (final : Data a)
    (htail : Effect suffix ro (sharedPtrState D g frames c b ro start (D-1)) T final 1) :
    Effect (serial (sharedPtrCode D g frames c b) ;;ᵥ suffix) ro start
      ((sharedPtrTimes D g frames c b).sum + T) final 1 := by
  have hstates (r : ℕ) (hr : r ≤ D-1) :
      Inv (sharedPtrState D g frames c b ro start r) ∧
        Countdown.Value (sharedPtrState D g frames c b ro start r) 8 i.val ∧
        Countdown.Value (sharedPtrState D g frames c b ro start r) 9 n ∧
        Countdown.Value (sharedPtrState D g frames c b ro start r) 11 p :=
    sharedPtrState_preserves f w c ro Inv S b i start U n p hcost hstack hinv h8 h9 h11 r hr
  have hlen : (sharedPtrCode (a := a) D g frames c b).length =
      (sharedPtrTimes D g frames c b).length := by
    simp [sharedPtrCode, sharedPtrTimes]
  have hstep (r : ℕ) (hr : r < (sharedPtrCode (a := a) D g frames c b).length) :
      Effect ((sharedPtrCode (a := a) D g frames c b)[r]'hr) ro
        (sharedPtrState D g frames c b ro start r)
        ((sharedPtrTimes D g frames c b)[r]'(by
          simpa [sharedPtrCode, sharedPtrTimes] using hr))
        (sharedPtrState D g frames c b ro start (r+1)) 1 := by
    have hrl : r < D-1 := by simpa [sharedPtrCode] using hr
    let j : Fin (D-1) := ⟨r, hrl⟩
    let p := fieldExpr D frames (2^g*b.val) (r+2)
    let x := c.ptr b j
    have hprev := hstates r (by omega)
    have hp := fieldExpr_gives f w c ro Inv S b i (r+2)
      (sharedPtrState D g frames c b ro start r) hprev.2.1 (by omega)
    have hx := S.ptr_value b i j (sharedPtrState D g frames c b ro start r) hprev.1 hprev.2.1
    have hl : Rank.field D frames (i.val + 2^g*b.val+1) (r+2) < localSize a := by
      have hfield := S.frame_bound b i (r+2) (by omega)
      have hind : indirectBase W N g base ≤ localSize a := by
        have h := layout_bounds f w c ro Inv S
        omega
      exact hfield.trans_le hind
    have hdepthP : p.depth ≤ 3 := by simp [p, fieldExpr, Expr.depth, Expr.cell]
    have hdepthX : x.depth ≤ U := (depth_le_cost x).trans (hcost.ptr b j)
    have hdpos := Expr.depth_pos x
    have hU : 1 ≤ U := by omega
    have hdepth : Expr.assignDepth p x ≤ U+2 := by
      unfold Expr.assignDepth
      omega
    have hfit : localSize a + Expr.assignDepth p x ≤ half a := by omega
    have hstore := store_update p x ro (sharedPtrState D g frames c b ro start r)
      (Rank.field D frames (i.val+2^g*b.val+1) (r+2))
      (StreamStage.ptr base w + S.idx (i.val+2^g*b.val) j) hp hx hl hfit
    have heq : sharedPtrState D g frames c b ro start (r+1) =
        Expr.assign ro (sharedPtrState D g frames c b ro start r) p x := by
      simp [sharedPtrState, p, x, j, hrl]
    rw [← assigned_state hp hx hl] at hstore
    simpa [sharedPtrCode, sharedPtrTimes, p, x, j, heq] using hstore
  have htail' : Effect suffix ro
      (sharedPtrState D g frames c b ro start (sharedPtrCode (a := a) D g frames c b).length)
      T final 1 := by
    simpa [sharedPtrCode] using htail
  have hh := serial_prefix_effect (sharedPtrTimes D g frames c b)
    (sharedPtrCode (a := a) D g frames c b) suffix ro start final
    (sharedPtrState D g frames c b ro start)
    T rfl hlen hstep htail'
  simpa using hh

theorem sharedPtrState_cell (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (b : Fin N) (i : Fin (2^g)) (start : Data a) (U n p : ℕ)
    (hcost : ExprCostBound U c) (hstack : localSize a + U + 20 ≤ half a)
    (hinv : Inv start) (h8 : Countdown.Value start 8 i.val)
    (h9 : Countdown.Value start 9 n) (h11 : Countdown.Value start 11 p)
    (j : Fin (D-1)) (r : ℕ) (hj : j.val < r) (hr : r ≤ D-1) :
    (sharedPtrState D g frames c b ro start r)
      (wordOfNat (a-1) (Rank.field D frames (i.val+2^g*b.val+1) (j.val+2))) =
      wordOfNat a (StreamStage.ptr base w + S.idx (i.val+2^g*b.val) j) := by
  induction r with
  | zero => omega
  | succ r ih =>
      have hrl : r < D-1 := by omega
      have hprevState := sharedPtrState_preserves f w c ro Inv S b i start U n p
        hcost hstack hinv h8 h9 h11 r (by omega)
      let outAddr := Rank.field D frames (i.val+2^g*b.val+1) (r+2)
      have hloc : outAddr < localSize a := by
        have hf := S.frame_bound b i (r+2) (by omega)
        have hl := layout_bounds f w c ro Inv S
        omega
      have hp := fieldExpr_gives f w c ro Inv S b i (r+2)
        (sharedPtrState D g frames c b ro start r) hprevState.2.1 (by omega)
      have hval := S.ptr_value b i ⟨r,hrl⟩ (sharedPtrState D g frames c b ro start r)
        hprevState.1 hprevState.2.1
      let pExpr := fieldExpr D frames (2^g*b.val) (r+2)
      let xExpr := c.ptr b ⟨r,hrl⟩
      have hstateEq : sharedPtrState D g frames c b ro start (r+1) =
          Expr.assign ro (sharedPtrState D g frames c b ro start r) pExpr xExpr := by
        simp [sharedPtrState, pExpr, xExpr, hrl]
      by_cases hcur : j.val = r
      · subst r
        rw [hstateEq, assigned_target hp hval hloc]
      · have hjr : j.val < r := by omega
        have hprev := ih hjr (by omega)
        rw [hstateEq, assigned_state hp hval hloc]
        have hneq : wordOfNat (a-1)
            (Rank.field D frames (i.val+2^g*b.val+1) (j.val+2)) ≠
            wordOfNat (a-1) outAddr := by
          intro he
          have heval := congrArg Fin.val he
          have hlocOld : Rank.field D frames (i.val+2^g*b.val+1) (j.val+2) <
              localSize a := by
            have hf := S.frame_bound b i (j.val+2) (by omega)
            have hl := layout_bounds f w c ro Inv S
            omega
          have hOldWord : Rank.field D frames (i.val+2^g*b.val+1) (j.val+2) <
              2^(a-1) := by simpa [half] using hlocOld.trans_le (localSize_le a)
          have hNewWord : outAddr < 2^(a-1) := by
            simpa [half] using hloc.trans_le (localSize_le a)
          rw [word_val hOldWord, word_val hNewWord] at heval
          have := heval
          simp [outAddr, Rank.field] at this
          omega
        rw [Function.update_of_ne hneq]
        exact hprev

theorem sharedPtrTimes_bound (c : CodeRows D N M) (b : Fin N) (U : ℕ)
    (hcost : ExprCostBound U c) :
    (sharedPtrTimes D g frames c b).sum ≤ (D-1)*(U+11) := by
  rw [sharedPtrTimes, List.sum_ofFn]
  have hpoint (j : Fin (D-1)) :
      (fieldExpr D frames (2^g*b.val) (j.val+2)).cost + (c.ptr b j).cost + 3 ≤ U+11 := by
    have hptr := hcost.ptr b j
    simp [fieldExpr, Expr.cost, Expr.cell] at hptr ⊢
    omega
  have hsum :
      (Finset.univ.sum fun j : Fin (D-1) =>
        (fieldExpr D frames (2^g*b.val) (j.val+2)).cost + (c.ptr b j).cost + 3) ≤
      Finset.univ.sum (fun _j : Fin (D-1) => U+11) := by
    apply Finset.sum_le_sum
    intro j hj
    exact hpoint j
  calc
    (Finset.univ.sum fun j : Fin (D-1) =>
      (fieldExpr D frames (2^g*b.val) (j.val+2)).cost + (c.ptr b j).cost + 3) ≤
        Finset.univ.sum (fun _j : Fin (D-1) => U+11) := hsum
    _ = (D-1)*(U+11) := by simp

theorem old_side (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (q j : ℕ) (hOld : Old D N g k base frames W f w q j) :
    j < Rank.field D frames (q+1) 0 ∨ indirectBase W N g base ≤ j := by
  have hl := layout_bounds f w c ro Inv S
  have hfieldLow : 16 ≤ Rank.field D frames (q+1) 0 := by
    rw [Rank.field]
    have hfr : 16 ≤ frames := S.low.trans S.frameStart_le_frames
    exact hfr.trans (Nat.le_add_right _ _)
  have hExt : indirectBase W N g base ≤ externalBase W base := by omega
  have hBase : indirectBase W N g base ≤ base := by omega
  unfold Old at hOld
  rcases hOld with hsmall | ⟨_,hframe⟩ | ⟨hind,hend⟩ |
      ⟨hext,hend⟩ | hbase
  · exact Or.inl (lt_of_lt_of_le (by omega) hfieldLow)
  · exact Or.inl hframe
  · exact Or.inr hind
  · exact Or.inr (hExt.trans hext)
  · exact Or.inr (hBase.trans hbase)

theorem frameAddr_avoids_old (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (q j slot : ℕ) (hq : q < N*2^g) (hOld : Old D N g k base frames W f w q j)
    (hj : j < localSize a) (hslot : slot ≤ D)
    (hcache : Rank.field D frames (q+1) 0 ≤ Rank.field D frames (q+1) slot)
    (hupper : Rank.field D frames (q+1) slot < indirectBase W N g base) :
    wordOfNat (a-1) j ≠ wordOfNat (a-1) (Rank.field D frames (q+1) slot) := by
  have hloc : Rank.field D frames (q+1) slot < localSize a := by
    obtain ⟨b,i,rfl⟩ := split_row hq
    have hf := S.frame_bound b i slot hslot
    have hl := layout_bounds f w c ro Inv S
    exact hf.trans_le (by omega)
  intro he
  have hv := congrArg Fin.val he
  have hvj := word_val (hj.trans_le (localSize_le a))
  have hvt : (wordOfNat (a-1) (Rank.field D frames (q+1) slot)).val =
      Rank.field D frames (q+1) slot := by
    simpa [half] using word_val (hloc.trans_le (localSize_le a))
  rw [hvj,hvt] at hv
  have hside := old_side f w c ro Inv S q j hOld
  omega

theorem sharedPtrState_keeps_old (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (b : Fin N) (i : Fin (2^g)) (start : Data a) (U n ptrVal q j : ℕ)
    (hcost : ExprCostBound U c) (hstack : localSize a + U + 20 ≤ half a)
    (hinv : Inv start) (h8 : Countdown.Value start 8 i.val)
    (h9 : Countdown.Value start 9 n) (h11 : Countdown.Value start 11 ptrVal)
    (hq : q = i.val+2^g*b.val) (hOld : Old D N g k base frames W f w q j)
    (hj : j < localSize a) :
    ∀ r, r ≤ D-1 →
      (sharedPtrState D g frames c b ro start r) (wordOfNat (a-1) j) =
        start (wordOfNat (a-1) j) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
      intro hr
      have hrl : r < D-1 := by omega
      have hprevState := sharedPtrState_preserves f w c ro Inv S b i start U n ptrVal
        hcost hstack hinv h8 h9 h11 r (by omega)
      let slot := r+2
      let addr := Rank.field D frames (i.val+2^g*b.val+1) slot
      have hloc : addr < localSize a := by
        have hf := S.frame_bound b i slot (by omega)
        have hl := layout_bounds f w c ro Inv S
        dsimp [addr,slot]
        exact hf.trans_le (by omega)
      have hcache : Rank.field D frames (q+1) 0 ≤ Rank.field D frames (q+1) slot := by
        rw [hq]
        simp only [Rank.field, Nat.add_zero]
        exact Nat.add_le_add_right (Nat.le_add_right _ _) _
      have hupper : Rank.field D frames (q+1) slot < indirectBase W N g base := by
        rw [hq]
        exact S.frame_bound b i slot (by omega)
      have hqBound : q < N*2^g := by
        calc
          q = i.val+2^g*b.val := hq
          _ < 2^g+2^g*b.val := Nat.add_lt_add_right i.isLt _
          _ = 2^g*(b.val+1) := by ring
          _ ≤ 2^g*N := Nat.mul_le_mul_left _ (by omega)
          _ = N*2^g := Nat.mul_comm _ _
      have hneq := frameAddr_avoids_old f w c ro Inv S q j slot hqBound hOld hj
        (by omega) hcache hupper
      have hneq' : wordOfNat (a-1) j ≠ wordOfNat (a-1) addr := by
        simpa [addr,slot,hq] using hneq
      let pExpr := fieldExpr D frames (2^g*b.val) slot
      let xExpr := c.ptr b ⟨r,hrl⟩
      have hp := fieldExpr_gives f w c ro Inv S b i slot
        (sharedPtrState D g frames c b ro start r) hprevState.2.1 (by omega)
      have hx := S.ptr_value b i ⟨r,hrl⟩ (sharedPtrState D g frames c b ro start r)
        hprevState.1 hprevState.2.1
      have heq : sharedPtrState D g frames c b ro start (r+1) =
          Expr.assign ro (sharedPtrState D g frames c b ro start r) pExpr xExpr := by
        simp [sharedPtrState, pExpr, xExpr, slot, hrl]
      rw [heq, assigned_state hp hx hloc, Function.update_of_ne hneq']
      exact ih (by omega)

theorem sharedPtrState_keeps_initial_slots (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (b : Fin N) (i : Fin (2^g)) (start : Data a) (U n ptrVal : ℕ)
    (hcost : ExprCostBound U c) (hstack : localSize a + U + 20 ≤ half a)
    (hinv : Inv start) (h8 : Countdown.Value start 8 i.val)
    (h9 : Countdown.Value start 9 n) (h11 : Countdown.Value start 11 ptrVal)
    (slot : ℕ) (hslot : slot < 2) :
    ∀ r, r ≤ D-1 →
      (sharedPtrState D g frames c b ro start r)
        (wordOfNat (a-1) (Rank.field D frames (i.val+2^g*b.val+1) slot)) =
      start (wordOfNat (a-1) (Rank.field D frames (i.val+2^g*b.val+1) slot)) := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
      intro hr
      have hrl : r < D-1 := by omega
      have hprevState := sharedPtrState_preserves f w c ro Inv S b i start U n ptrVal
        hcost hstack hinv h8 h9 h11 r (by omega)
      let target := Rank.field D frames (i.val+2^g*b.val+1) (r+2)
      let query := Rank.field D frames (i.val+2^g*b.val+1) slot
      have hlocTarget : target < localSize a := by
        have hf := S.frame_bound b i (r+2) (by omega)
        have hl := layout_bounds f w c ro Inv S
        exact hf.trans_le (by omega)
      have hlocQuery : query < localSize a := by
        have hf := S.frame_bound b i slot (by omega)
        have hl := layout_bounds f w c ro Inv S
        exact hf.trans_le (by omega)
      have hlt : query < target := by
        dsimp [query,target]
        simp only [Rank.field]
        have hs : slot < r+2 := by omega
        omega
      have hneq : wordOfNat (a-1) query ≠ wordOfNat (a-1) target := by
        intro he
        have hv := congrArg Fin.val he
        rw [word_val (hlocQuery.trans_le (localSize_le a)),
            word_val (hlocTarget.trans_le (localSize_le a))] at hv
        omega
      let pExpr := fieldExpr D frames (2^g*b.val) (r+2)
      let xExpr := c.ptr b ⟨r,hrl⟩
      have hp := fieldExpr_gives f w c ro Inv S b i (r+2)
        (sharedPtrState D g frames c b ro start r) hprevState.2.1 (by omega)
      have hx := S.ptr_value b i ⟨r,hrl⟩ (sharedPtrState D g frames c b ro start r)
        hprevState.1 hprevState.2.1
      have heq : sharedPtrState D g frames c b ro start (r+1) =
          Expr.assign ro (sharedPtrState D g frames c b ro start r) pExpr xExpr := by
        simp [sharedPtrState, pExpr, xExpr, hrl]
      have haddrEq : wordOfNat (a-1) target =
          wordOfNat (a-1) (Rank.field D frames (i.val+2^g*b.val+1) (r+2)) := by rfl
      rw [heq, assigned_state hp hx hlocTarget, haddrEq, Function.update_of_ne hneq]
      exact ih (by omega)

theorem row_step (f : Control.Format) (w : Wiring) (c : CodeRows D N M)
    (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (U : ℕ) (hcost : ExprCostBound U c)
    (hstack : localSize a + U + 128 ≤ half a)
    (tail : TailStep S U)
    (b : Fin N) (i : Fin (2^g)) (rem : ℕ) (s : Data a)
    (hpre : Prefix S (i.val+2^g*b.val) s)
    (h8 : Countdown.Value s 8 i.val) (h9 : Countdown.Value s 9 (rem+1)) :
    ∃ t, Effect (groupBody D N g k base frames W c b) ro s
        (rowTime D U (externalBits w f (i.val+2^g*b.val)).length) t 1 ∧
      Prefix S (i.val+2^g*b.val+1) t ∧ Countdown.Value t 8 (i.val+1) ∧
      Countdown.Value t 9 rem := by
  have hd := S.dim_pos
  let q := i.val+2^g*b.val
  let rowOffset := 2^g*b.val
  let cacheExpr := fieldExpr D frames rowOffset 0
  let portExpr := fieldExpr D frames rowOffset 1
  let indExpr := indirectAddr N g base W b.val
  have hq := Tail.row_number b i
  have hbase := layout_bounds f w c ro Inv S
  have hlocal16 : 16 ≤ localSize a := by omega
  have h8local : 8 < localSize a := by omega
  have h9local : 9 < localSize a := by omega
  have h11local : 11 < localSize a := by omega
  have hcacheG := fieldExpr_gives f w c ro Inv S b i 0 s h8 (by omega)
  have hcacheV := S.cache b i s hpre.inv h8
  have hcacheLocal : Rank.field D frames (q+1) 0 < localSize a := by
    have hf := S.frame_bound b i 0 (Nat.zero_le _)
    exact hf.trans_le (by omega)
  have hcacheHigh : S.frameStart ≤ Rank.field D frames (q+1) 0 := by
    rw [Rank.field]
    calc
      S.frameStart ≤ frames := S.frameStart_le_frames
      _ ≤ frames + 0 := by simp
      _ ≤ frames + 0 + 2^Rank.shift D * (q+1) := Nat.le_add_right _ _
  let s₁ := Expr.assign ro s cacheExpr (c.cache b)
  have hcacheEff : Effect (Expr.assignCode a cacheExpr (c.cache b)) ro s
      (cacheExpr.cost + (c.cache b).cost + 3) s₁ 1 := by
    simpa [s₁] using Effect.write cacheExpr (c.cache b) ro s (by
      have hdp : cacheExpr.depth ≤ 3 := by simp [cacheExpr,fieldExpr,Expr.depth,Expr.cell]
      have hdx : (c.cache b).depth ≤ U := (depth_le_cost _).trans (hcost.cache b)
      have hU : 1 ≤ U := by have := Expr.depth_pos (c.cache b); omega
      have hd : Expr.assignDepth cacheExpr (c.cache b) ≤ U+2 := by
        unfold Expr.assignDepth
        omega
      omega)
  have hstate₁ := frameStore_preserves f w c ro Inv S cacheExpr (c.cache b) s
    (Rank.field D frames (q+1) 0)
    (RankedLeaves.cached f (Evaluator.group (Rank.item w q).short (w.inputs (Rank.item w q))))
    (rem+1) (cursor N g k base W f w q) i.val
    hpre.inv h8 h9 hpre.addr hcacheG hcacheV hcacheLocal hcacheHigh
  have hcacheSaved₁ := assigned_target hcacheG hcacheV hcacheLocal
  have hrow₁ := hstate₁.2.1
  have hindValue₁ : Gives ro s₁ indExpr (indirectBase W N g base + q) := by
    simpa only [indExpr, indirectAddr, q, Nat.add_assoc] using
        (indirectExpr_gives f w c ro Inv S b i s₁ hrow₁)
  have hportG := fieldExpr_gives f w c ro Inv S b i 1 s₁ hrow₁ S.dim_pos
  have hportLocal : Rank.field D frames (q+1) 1 < localSize a := by
    have hf := S.frame_bound b i 1 S.dim_pos
    exact hf.trans_le (by omega)
  have hportHigh : S.frameStart ≤ Rank.field D frames (q+1) 1 := by
    rw [Rank.field]
    calc
      S.frameStart ≤ frames := S.frameStart_le_frames
      _ ≤ frames + 1 := Nat.le_add_right _ _
      _ ≤ frames + 1 + 2^Rank.shift D * (q+1) := Nat.le_add_right _ _
  let s₂ := Expr.assign ro s₁ portExpr indExpr
  have hportEff : Effect (Expr.assignCode a portExpr indExpr) ro s₁
      (portExpr.cost + indExpr.cost + 3) s₂ 1 := by
    simpa [s₂] using Effect.write portExpr indExpr ro s₁ (by
      have hdp : portExpr.depth ≤ 3 := by simp [portExpr,fieldExpr,Expr.depth,Expr.cell]
      have hdx : indExpr.depth ≤ 3 := by simp [indExpr,indirectAddr,Expr.depth,Expr.cell]
      have hd : Expr.assignDepth portExpr indExpr ≤ 4 := by
        unfold Expr.assignDepth
        omega
      omega)
  have hstate₂ := frameStore_preserves f w c ro Inv S portExpr indExpr s₁
    (Rank.field D frames (q+1) 1) (indirectBase W N g base + q) (rem+1)
    (cursor N g k base W f w q) i.val hstate₁.1 hstate₁.2.1 hstate₁.2.2.1
    hstate₁.2.2.2 hportG hindValue₁ hportLocal hportHigh
  let u := sharedPtrState D g frames c b ro s₂ (D-1)
  have hstateU := sharedPtrState_preserves f w c ro Inv S b i s₂ U (rem+1)
    (cursor N g k base W f w q) hcost (by omega) hstate₂.1 hstate₂.2.1
    hstate₂.2.2.1 hstate₂.2.2.2 (D-1) (Nat.le_refl _)
  have hcacheU : u (wordOfNat (a-1) (Rank.field D frames (q+1) 0)) =
      wordOfNat a (RankedLeaves.cached f (Evaluator.group (Rank.item w q).short
        (w.inputs (Rank.item w q)))) := by
    have hkeepPort : s₂ (wordOfNat (a-1) (Rank.field D frames (q+1) 0)) =
        s₁ (wordOfNat (a-1) (Rank.field D frames (q+1) 0)) := by
      have hne := row_frame_word_ne f w c ro Inv S b i 1 0 (by omega) (by omega) (by omega)
      exact store_keeps_at portExpr indExpr ro s₁ (Rank.field D frames (q+1) 1)
        (indirectBase W N g base+q) (Rank.field D frames (q+1) 0)
        hportG hindValue₁ hportLocal hne.symm
    have hkeepShared := sharedPtrState_keeps_initial_slots f w c ro Inv S b i s₂ U
      (rem+1) (cursor N g k base W f w q) hcost (by omega) hstate₂.1 hstate₂.2.1
      hstate₂.2.2.1 hstate₂.2.2.2 0 (by omega) (D-1) (Nat.le_refl _)
    exact hkeepShared.trans (hkeepPort.trans hcacheSaved₁)
  have hextU : u (wordOfNat (a-1) (Rank.field D frames (q+1) 1)) =
      wordOfNat a (indirectBase W N g base + q) := by
    have hkeepShared := sharedPtrState_keeps_initial_slots f w c ro Inv S b i s₂ U
      (rem+1) (cursor N g k base W f w q) hcost (by omega) hstate₂.1 hstate₂.2.1
      hstate₂.2.2.1 hstate₂.2.2.2 1 (by omega) (D-1) (Nat.le_refl _)
    exact hkeepShared.trans (assigned_target hportG hindValue₁ hportLocal)
  have hsharedU : ∀ j : Fin (D-1),
      u (wordOfNat (a-1) (Rank.field D frames (q+1) (j.val+2))) =
        wordOfNat a (StreamStage.ptr base w + S.idx q j) := by
    intro j
    have hj := sharedPtrState_cell f w c ro Inv S b i s₂ U (rem+1)
      (cursor N g k base W f w q) hcost (by omega) hstate₂.1 hstate₂.2.1
      hstate₂.2.2.1 hstate₂.2.2.2 j (D-1) j.isLt (Nat.le_refl _)
    simpa [u,q] using hj
  have hrowTail := Prefix.finish_row (S := S) tail b i rem hpre hstateU.1
    hstateU.2.1 hstateU.2.2.1 hstateU.2.2.2
    (by
      intro j hj hOld
      have hcacheKeep : s₁ (wordOfNat (a-1) j) = s (wordOfNat (a-1) j) := by
        have hne := frameAddr_avoids_old f w c ro Inv S q j 0 hq hOld hj (by omega)
          (by simp [Rank.field]) (S.frame_bound b i 0 (Nat.zero_le _))
        exact store_keeps_at cacheExpr (c.cache b) ro s
          (Rank.field D frames (q+1) 0)
          (RankedLeaves.cached f (Evaluator.group (Rank.item w q).short (w.inputs (Rank.item w q))))
          j hcacheG hcacheV hcacheLocal hne
      have hportKeep : s₂ (wordOfNat (a-1) j) = s₁ (wordOfNat (a-1) j) := by
        have hne := frameAddr_avoids_old f w c ro Inv S q j 1 hq hOld hj (by omega)
          (by simp [Rank.field]) (S.frame_bound b i 1 S.dim_pos)
        exact store_keeps_at portExpr indExpr ro s₁
          (Rank.field D frames (q+1) 1) (indirectBase W N g base+q) j
          hportG hindValue₁ hportLocal hne
      have hsharedKeep := sharedPtrState_keeps_old f w c ro Inv S b i s₂ U
        (rem+1) (cursor N g k base W f w q) q j hcost (by omega)
        hstate₂.1 hstate₂.2.1 hstate₂.2.2.1 hstate₂.2.2.2 rfl hOld hj
        (D-1) (Nat.le_refl _)
      exact hsharedKeep.trans (hportKeep.trans hcacheKeep)
    ) hcacheU hextU hsharedU
  obtain ⟨t,hTail,hPrefix,h8Final,h9Final⟩ := hrowTail
  have hsharedEff := sharedPtr_prefix_effect f w c ro Inv S b i s₂ U
    (U + 80 + (U+72)*(externalBits w f q).length)
    (rem+1) (cursor N g k base W f w q) hcost (by omega)
    hstate₂.1 hstate₂.2.1 hstate₂.2.2.1 hstate₂.2.2.2
    (rowTail N g k base W c b) t hTail
  have hfull := hcacheEff.prepend (hportEff.prepend hsharedEff)
  have hcostCache : cacheExpr.cost + (c.cache b).cost + 3 ≤ U+11 := by
    simp [cacheExpr, fieldExpr, Expr.cost, Expr.cell]
    have := hcost.cache b
    omega
  have hcostPort : portExpr.cost + indExpr.cost + 3 = 17 := by
    simp [portExpr, indExpr, fieldExpr, indirectAddr, Expr.cost, Expr.cell]
  have hsharedTime := sharedPtrTimes_bound (g := g) (frames := frames) c b U hcost
  have htimedown : cacheExpr.cost + (c.cache b).cost + 3 +
      (portExpr.cost + indExpr.cost + 3 +
        ((sharedPtrTimes D g frames c b).sum +
          (U+80+(U+72)*(externalBits w f q).length))) ≤
      rowTime D U (externalBits w f q).length := by
    have hmul : (D-1)*(U+11)+(U+11) = D*(U+11) := by
      rw [← Nat.succ_mul, show (D-1).succ = D by omega]
    rw [Nat.mul_add D] at hmul
    unfold rowTime
    rw [Nat.succ_mul D U]
    omega
  exact ⟨t,hfull.mono htimedown,hPrefix,h8Final,h9Final⟩

end SuperlinearMcsp.WordBlock.VM.Write
