/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.ExecuteWord
import SuperlinearMcsp.BlockWeight

/-!
# Instruction execution for the 13-opcode bytecode interpreter
-/

set_option autoImplicit false

noncomputable section

namespace SuperlinearMcsp.WordBlock

open ProgramISA Execution Memory
open scoped Classical

variable {r c a n m t : ℕ}

namespace VM

open Block

variable {x y : Store 32 a} {ro s : Data a} {l : Line a} {pc : Word a}

theorem compute_eq (ha : 1 ≤ a) (h : Args ro s l x) (hk : l.op.number < 9) :
    ∃ z, (computeValue l.op.number).Computes x 3 z ∧ StateAt ro s (l.next s) z ∧
      z.regs 16 = value l.toAction ro s ∧ z.regs 5 = top l.dst := by
  rcases l with ⟨⟨op, dst, rx, ry, imm⟩, wz, wn⟩
  cases op with
  | immediate =>
    refine ⟨_, (copyReg_eq 16 13 x).mono (by decide : 1 ≤ 3), h.toStateAt.temp _,
      (put_eq x 16 _).trans h.imm, (put_ne x _ (by decide)).trans h.dst⟩
  | plus =>
    refine ⟨_, (plus_eq 16 6 7 x).mono (by decide : 1 ≤ 3), h.toStateAt.temp _, ?_,
      (put_ne x _ (by decide)).trans h.dst⟩
    rw [put_eq, h.first, h.second]; rfl
  | shiftL =>
    refine ⟨_, (sh_eq 16 6 7 x .left).mono (by decide : 1 ≤ 3), h.toStateAt.temp _, ?_,
      (put_ne x _ (by decide)).trans h.dst⟩
    rw [put_eq, h.first, h.second]; rfl
  | shiftR =>
    refine ⟨_, (sh_eq 16 6 7 x .right).mono (by decide : 1 ≤ 3), h.toStateAt.temp _, ?_,
      (put_ne x _ (by decide)).trans h.dst⟩
    rw [put_eq, h.first, h.second]; rfl
  | mask =>
    refine ⟨_, (bitOp_eq 16 6 7 x .and).mono (by decide : 1 ≤ 3), h.toStateAt.temp _, ?_,
      (put_ne x _ (by decide)).trans h.dst⟩
    rw [put_eq, h.first, h.second]; rfl
  | join =>
    refine ⟨_, (bitOp_eq 16 6 7 x .or).mono (by decide : 1 ≤ 3), h.toStateAt.temp _, ?_,
      (put_ne x _ (by decide)).trans h.dst⟩
    rw [put_eq, h.first, h.second]; rfl
  | xor =>
    refine ⟨_, (bitOp_eq 16 6 7 x .xor).mono (by decide : 1 ≤ 3), h.toStateAt.temp _, ?_,
      (put_ne x _ (by decide)).trans h.dst⟩
    rw [put_eq, h.first, h.second]; rfl
  | load => exact load_eq ha h
  | peek => exact peek_eq ha h
  | store | nop | reject | draw => simp [Op.number] at hk

theorem value_update (hk : l.op.number < 9) :
    Function.update s l.dst (value l.toAction ro s) = l.toAction.update ro s := by
  rcases l with ⟨⟨op, dst, rx, ry, imm⟩, wz, wn⟩
  cases op <;> simp [Op.number, value, Action.update] at hk ⊢

def execOp (k : ℕ) : Block 32 :=
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => (computeValue k).thenDo (save 5 16)
  | 9 => pointer.thenDo (save 16 7)
  | 10 => skip
  | 11 => reject
  | 12 => (draw 16).thenDo (save 5 16)
  | _ => reject

def step : Block 32 := prelude.thenDo (dispatch 13 execOp)

def stepTicks : ℕ := 48

private theorem execOp_lt9 {k : ℕ} (hk : k < 9) :
    execOp k = (computeValue k).thenDo (save 5 16) := by
  interval_cases k <;> rfl

theorem step_det (ha : 4 ≤ a) (h : StateAt ro s pc x) (hi : At ro pc l)
    (hrej : l.op ≠ .reject) (hdraw : l.op ≠ .draw) :
    ∃ y, step.Computes x stepTicks y ∧ StateAt ro (l.toAction.update ro s) (l.next s) y := by
  obtain ⟨z, hz, hargs, hop⟩ := prepare (by omega) h hi
  have hlt : l.op.number < 2 ^ a :=
    l.op.number_lt.trans_le (le_trans (by decide : 13 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide) ha))
  obtain ⟨ys, hdisp, y, rfl, hst⟩ :=
    dispatch_runs (n := 13) (m := 4) (i := l.op.number) (f := execOp)
      l.op.number_lt hlt hargs.dec hop
      (fun ys ↦ ∃ y, ys = [y] ∧ StateAt ro (l.toAction.update ro s) (l.next s) y) (by
        intro u hsame
        have hu := hargs.same hsame
        by_cases hk : l.op.number < 9
        · rw [execOp_lt9 hk]
          obtain ⟨w, hw, hws, hv16, hv5⟩ := compute_eq (by omega) hu hk
          refine ⟨[w.save 5 16], hw.thenCompute (save_eq 5 16 w), w.save 5 16, rfl, ?_⟩
          rw [← value_update hk]
          exact hws.save (by omega) hv5 hv16
        · rcases l with ⟨⟨op, dst, rx, ry, imm⟩, wz, wn⟩
          cases op with
          | store =>
            have hp := (pointer_eq (by omega) hu).thenCompute (save_eq 16 7 _)
            have hst16 : ((u.put 16 (bottom (lower (s rx)))).put 16 (top (lower (s rx)))).regs 16 =
                top (lower (s rx)) := put_eq _ 16 _
            have hst7 : ((u.put 16 (bottom (lower (s rx)))).put 16 (top (lower (s rx)))).regs 7 =
                s ry := by
              rw [put_ne _ _ (by decide), put_ne _ _ (by decide), hu.second]
            exact ⟨_, hp.mono (by decide : 2 + 1 ≤ 4), _, rfl,
              ((hu.toStateAt.temp _).temp _).save (by omega) hst16 hst7⟩
          | nop =>
            exact ⟨[u], (skip_eq u).mono (by decide : 1 ≤ 4), u, rfl, hu.toStateAt⟩
          | reject => exact (hrej rfl).elim
          | draw => exact (hdraw rfl).elim
          | immediate | plus | shiftL | shiftR | mask | join | xor | load | peek =>
            simp [Op.number] at hk)
  exact ⟨y, hz.thenRun hdisp, hst⟩

theorem step_reject (ha : 4 ≤ a) (h : StateAt ro s pc x) (hi : At ro pc l)
    (hrej : l.op = .reject) :
    step.Runs x stepTicks [] := by
  obtain ⟨z, hz, hargs, hop⟩ := prepare (by omega) h hi
  have hlt : l.op.number < 2 ^ a :=
    l.op.number_lt.trans_le (le_trans (by decide : 13 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide) ha))
  obtain ⟨ys, hdisp, rfl⟩ :=
    dispatch_runs (n := 13) (m := 4) (i := l.op.number) (f := execOp)
      l.op.number_lt hlt hargs.dec hop (fun ys ↦ ys = []) (by
        intro u _
        have hnum : l.op.number = 11 := by rw [hrej]; rfl
        rw [hnum]
        exact ⟨[], (reject_eq u).mono (by decide : 1 ≤ 4), rfl⟩)
  exact hz.thenRun hdisp

theorem step_draw (ha : 4 ≤ a) (h : StateAt ro s pc x) (hi : At ro pc l)
    (hdraw : l.op = .draw) :
    ∃ f : Word a → Store 32 a, step.Runs x stepTicks ((List.finRange (2 ^ a)).map f) ∧
      ∀ w : Word a, StateAt ro (Function.update s l.dst w) (l.next s) (f w) := by
  obtain ⟨z, hz, hargs, hop⟩ := prepare (by omega) h hi
  have hlt : l.op.number < 2 ^ a :=
    l.op.number_lt.trans_le (le_trans (by decide : 13 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by decide) ha))
  obtain ⟨ys, hdisp, f, rfl, hst⟩ :=
    dispatch_runs (n := 13) (m := 4) (i := l.op.number) (f := execOp)
      l.op.number_lt hlt hargs.dec hop
      (fun ys ↦ ∃ f : Word a → Store 32 a, ys = (List.finRange (2 ^ a)).map f ∧
        ∀ w, StateAt ro (Function.update s l.dst w) (l.next s) (f w)) (by
        intro u hsame
        have hu := hargs.same hsame
        have hnum : l.op.number = 12 := by rw [hdraw]; rfl
        rw [hnum]
        let f : Word a → Store 32 a := fun w ↦ (u.put 16 w).save 5 16
        have hruns := (draw_eq 16 u).bind (B := save 5 16) (fun v ↦ [v.save 5 16])
          (fun v _ ↦ save_eq 5 16 v)
        have hfm : ∀ (l : List (Store 32 a)),
            l.flatMap (fun v ↦ [v.save 5 16]) = l.map (fun v ↦ v.save 5 16) := by
          intro l; induction l with
          | nil => rfl
          | cons hd tl ih => simp [ih]
        have hlist :
            ((List.range (2 ^ a)).map (fun v ↦ u.put 16 (wordOfNat a v))).flatMap
              (fun v ↦ [v.save 5 16]) = (List.finRange (2 ^ a)).map f := by
          rw [hfm, List.map_map]
          apply List.ext_getElem
          · simp
          · intro i hi₁ hi₂
            simp only [List.getElem_map, List.getElem_range, List.getElem_finRange,
              Function.comp_apply, f]
            have hlt' : i < 2 ^ a := by simpa using hi₂
            have hw : wordOfNat a i = ⟨i, hlt'⟩ := Fin.ext (Nat.mod_eq_of_lt hlt')
            rw [hw]
            rfl
        rw [hlist] at hruns
        refine ⟨(List.finRange (2 ^ a)).map f, hruns.mono (by decide : 1 + 1 ≤ 4), f, rfl, ?_⟩
        intro w
        exact (hu.toStateAt.temp w).save (by omega)
          ((put_ne u _ (by decide)).trans hu.dst) (put_eq u 16 w))
  exact ⟨f, hz.thenRun hdisp, hst⟩

end VM

end SuperlinearMcsp.WordBlock
