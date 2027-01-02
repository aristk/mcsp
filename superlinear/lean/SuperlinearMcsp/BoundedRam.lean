/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.LogCheck

/-!
# Width bounds for the computation certificate

The RAM truncates stored data and addresses. The record alphabet also holds the
time field and the reserved addresses used by the final padding. These physical
bounds suffice for the path-count identity for every initial string, with no
assumption about the contents of untrusted headers.
-/

namespace SuperlinearMcsp.BoundedRam

open Execution Memory Initialization ChoiceTape LogBuffer WordRead

variable {σ : Type}

def clipOp (a b : Nat) : Step σ → Step σ
  | .internal s => .internal s
  | .load i next => .load (i % 2 ^ a) next
  | .store i v s => .store (i % 2 ^ a) (v % 2 ^ b) s

def clip (a b : Nat) (p : Code σ) : Code σ := fun r ↦
  match p r with
  | .guess next => .guess next
  | .ordinary act => .ordinary (clipOp a b act)

def FitsOp (base b : Nat) : Step σ → Prop
  | .internal _ => True
  | .load i _ => i < base
  | .store i v _ => i < base ∧ v < 2 ^ b

theorem clipped (a b : Nat) (p : Code σ) (r : σ × ChoiceTape.Tape) :
    FitsOp (2 ^ a) b (fixed (clip a b p) r) := by
  obtain ⟨r, xs⟩ := r
  cases xs with
  | nil => trivial
  | cons x xs =>
    simp only [fixed, clip]
    cases p r with
    | guess => trivial
    | ordinary act =>
      dsimp only
      split
      · cases act with
        | internal => trivial
        | load => exact Nat.mod_lt _ (Nat.two_pow_pos a)
        | store => exact ⟨Nat.mod_lt _ (Nat.two_pow_pos a), Nat.mod_lt _ (Nat.two_pow_pos b)⟩
      · trivial

variable {f : Format} {xs : List Access} {e : Access}

theorem cons (he : e.addr < f.base) (hd : Fits f.b e) (hr : InRange f xs) :
    InRange f (e :: xs) := by
  refine ⟨?_, ?_⟩
  · intro r h
    rcases List.mem_cons.mp h with rfl | h
    · exact he
    · exact hr.bounded r h
  · intro r h
    rcases List.mem_cons.mp h with rfl | h
    · exact hd
    · exact hr.fields r h

theorem safe (p : Program σ) (hp : ∀ r, FitsOp f.base f.b (p r)) (hb : f.base ≤ 2 ^ f.b)
    (n t : Nat) (ht : t + n ≤ 2 ^ f.b) (s : State σ) (m : Mem)
    (hm : ∀ i, m i < 2 ^ f.b) : InRange f (execute p n t s m).accesses := by
  have hn : InRange f [] := ⟨by simp [Bounded], by simp⟩
  induction n generalizing t s m with
  | zero => cases s <;> exact hn
  | succ n ih =>
    cases s with
    | halt => exact hn
    | live r =>
      have he := hp r
      rw [execute]
      cases ha : p r with
      | internal s => exact ih _ (by omega) s m hm
      | load i next =>
        rw [ha, FitsOp] at he
        exact cons he ⟨Nat.lt_of_lt_of_le he hb, by dsimp; omega, hm i, hm i⟩
          (ih (t + 1) (by omega) _ m hm)
      | store i v s =>
        rw [ha, FitsOp] at he
        refine cons he.1 ⟨Nat.lt_of_lt_of_le he.1 hb, ?_, hm i, he.2⟩
          (ih (t + 1) (by omega) s _ ?_)
        · dsimp
          omega
        · intro j
          simp only [write]
          split
          · exact he.2
          · exact hm j

theorem counted {input : Bits} (p : Code σ) (s : State σ) {a w : Nat}
    (hbase : f.base = 2 ^ a) (hf : Valid f input) :
    LogCheck.total (clip a f.b p) (.halt true) (2 ^ w) f input +
      LogCheck.total (clip a f.b p) s (2 ^ w) f input =
        1 + runPaths (clip a f.b p) (2 ^ w) f.n s (startMem input) := by
  apply LogCheck.sum_with_extra _ _ (Nat.two_pow_pos _) hf
  intro tape
  have hb : f.base ≤ 2 ^ f.b := Nat.le_trans (Nat.le_add_right ..) hf.endBelow
  refine safe _ (by rw [hbase]; exact clipped a f.b p) hb _ _ ?_ _ _ ?_
  · have := hf.lengthFits
    omega
  · intro i
    exact Nat.lt_of_le_of_lt (Bool.toNat_le _) (Nat.lt_of_le_of_lt hf.bits Nat.lt_two_pow_self)

end SuperlinearMcsp.BoundedRam
