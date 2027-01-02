/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWrite

/-!
# Initializing the length, pointer and buffer registers before both scans
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

theorem set_effect (ro s : Data a) (hi : i < localSize a) (hm : m < 2 ^ a)
    (hf : localSize a + 3 ≤ half a) :
    Effect (assignCode a (.const i) (.const m)) ro s 5 (Expr.set s i m) 1 :=
  Expr.write hi (Gives.constant ro s hm) hf

theorem set_keep (s : Data a) (m : ℕ) (hi : i < r) (hr : r ≤ localSize a)
    (x : Addr a) (hx : r ≤ x.val) : Expr.set s i m x = s x := by
  have he : x ≠ wordOfNat (a-1) i := by
    intro he
    rw [he,word_val ((hi.trans_le hr).trans_le (localSize_le a))] at hx
    omega
  rw [Expr.set,Function.update_of_ne he]

namespace Setup

def code (M g base W a : ℕ) : Fragment a :=
  serial [assignCode a (.const 0) (.const (M * 2^g)),
    assignCode a (.const 1) (.const base),
    assignCode a (.const 2) (.const (base + M*2^g)),
    assignCode a (.const 3) (.const (base + 2*M*2^g)),
    assignCode a (.const 11) (.const (externalBase W base)),
    assignCode a (.const 8) (.const 0),
    assignCode a (.const 9) (.const 0)]

def state (M g base W : ℕ) (s : Data a) : Data a :=
  let s := Expr.set s 0 (M * 2^g)
  let s := Expr.set s 1 base
  let s := Expr.set s 2 (base + M*2^g)
  let s := Expr.set s 3 (base + 2*M*2^g)
  let s := Expr.set s 11 (externalBase W base)
  Expr.set (Expr.set s 8 0) 9 0

theorem same (hl : 16 ≤ localSize a) (x : Addr a) (hx : 16 ≤ x.val) :
    state M g base W s x = s x := by
  unfold state
  simp only [set_keep _ _ (by decide : 9 < 16) hl x hx,
    set_keep _ _ (by decide : 8 < 16) hl x hx,set_keep _ _ (by decide : 11 < 16) hl x hx,
    set_keep _ _ (by decide : 3 < 16) hl x hx,set_keep _ _ (by decide : 2 < 16) hl x hx,
    set_keep _ _ (by decide : 1 < 16) hl x hx,set_keep _ _ (by decide : 0 < 16) hl x hx]

theorem bounds (S : Spec D N M g k base frames W a f w c ro Inv) :
    16 ≤ localSize a ∧ base+2*M*2^g < 2^a := by
  obtain ⟨hl,hh,he,hu⟩ := layout_bounds f w c ro Inv S
  have hb := S.stop_bound
  unfold StreamStage.stop StreamStage.buf StreamStage.ptr at hb
  rw [S.shared] at hb
  have hs : localSize a < 2^a := by
    have h₀ : a ≥ 1 := by
      by_contra! h
      rw [show a = 0 by omega] at hu
      unfold localSize at hu
      norm_num at hu
      omega
    exact Nat.pow_lt_pow_right (by decide) (by omega : a - 2 < a)
  rw [mul_assoc 2 M]
  omega

theorem registers (hl : 16 ≤ localSize a) (hu : base+2*M*2^g < 2^a) (s : Data a) :
    let t := state M g base W s
    Countdown.Value t 0 (M*2^g) ∧ Countdown.Value t 1 base ∧
    Countdown.Value t 2 (base + M*2^g) ∧ Countdown.Value t 3 (base + 2*M*2^g) ∧
    Countdown.Value t 11 (externalBase W base) ∧ Countdown.Value t 8 0 ∧
    Countdown.Value t 9 0 := by
  rw [mul_assoc 2 M] at hu
  dsimp only [state]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    repeat first
      | apply Countdown.self; unfold externalBase; omega
      | apply Countdown.self; rw [mul_assoc 2 M]; omega
      | apply Countdown.self; omega
      | refine Countdown.other ?_ _ (by omega) (by omega) (by decide)

theorem prepend {tail : Fragment a} (hl : 16 ≤ localSize a)
    (hu : base+2*M*2^g < 2^a) (hf : localSize a + 3 ≤ half a)
    (hs : Effect tail ro (state M g base W s) T t 1) :
    Effect (code M g base W a ;;ᵥ tail) ro s (35+T) t 1 := by
  have hw : externalBase W base ≤ base := Nat.sub_le _ _
  have hx : base+2*(M*2^g) < 2^a := by rwa [← mul_assoc]
  simp only [code,serial,seq_assoc]
  rw [show 35+T=5+(5+(5+(5+(5+(5+(5+T)))))) by omega]
  iterate 7
    apply (set_effect _ _ (by omega) (by omega) hf).prepend
  have he : empty ;;ᵥ tail = tail := by cases tail; simp [empty, Fragment.seq]
  rw [he]
  exact hs

end Setup

end SuperlinearMcsp.WordBlock.VM.Write
