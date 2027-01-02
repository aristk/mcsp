/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMArith

/-!
# Countdown loops with variable body costs and early rejection
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Countdown

open Expr ProgramISA
open scoped Classical

variable {a i n m j T : ℕ} {ro s t u : Data a} {x : Fragment a}

def Value (s : Data a) (i n : ℕ) := (s (wordOfNat (a-1) i)).val = n

theorem read (ro : Data a) (hi : i < localSize a) (h : Value s i n) : Gives ro s (cell i) n := by
  rw [← show _ = n from h]
  exact at_cell ro s hi

theorem self (s : Data a) (i : ℕ) (hn : n < 2 ^ a) : Value (Expr.set s i n) i n :=
  set_self s i hn

theorem other (h : Value s i n) (m : ℕ) (hi : i < localSize a) (hj : j < localSize a)
    (hne : i ≠ j) : Value (Expr.set s j m) i n := by
  rw [Value,set_other s m hj hi hne]
  exact h

theorem restore (h : Value s i n) : Expr.set s i n = s := by
  have he : wordOfNat a n = s (wordOfNat (a-1) i) := by
    rw [← show _ = n from h,word_equal]
  rw [Expr.set,he]
  exact Function.update_eq_self _ _

theorem overwrite (s : Data a) (i n m : ℕ) : Expr.set (Expr.set s i n) i m = Expr.set s i m :=
  Function.update_idem ..

def decrement (a i : ℕ) := assignCode a (.const i) (dec a (cell i))

theorem dec_size (a i : ℕ) : (decrement a i).size = 10 := rfl

theorem tick (ro : Data a) (hi : i < localSize a) (h : Value s i (n+1))
    (hf : localSize a + 3 ≤ half a) :
    Effect (decrement a i) ro s 10 (Expr.set s i n) 1 :=
  write hi (read ro hi h).pred hf

def loop (i : ℕ) (x : Fragment a) := Effect.whileNZ (cell i) x

theorem size (i : ℕ) (x : Fragment a) : (loop i x).size = 5 + x.size := by
  rw [loop,Effect.while_size]
  rfl

theorem run (hi : i < localSize a) (hf : localSize a + 2 ≤ half a)
    (states : ℕ → Data a) (time : ℕ → ℕ) (factor : ℕ → ZMod 2)
    (hc : ∀ j ≤ n, Value (states j) i j)
    (hb : ∀ j < n, Effect x ro (states (j+1)) (time j) (states j) (factor j)) :
    Effect (loop i x) ro (states n) (5*(n+1) + ((List.range n).map time).sum)
      (states 0) (((List.range n).map factor).prod) := by
  induction n with
  | zero =>
    simp only [List.range_zero,List.map_nil,List.sum_nil,List.prod_nil]
    exact Effect.done (cell i) x ro (states 0) hf (read ro hi (hc 0 le_rfl)).zero
  | succ n ih =>
    have h := ih (fun j hj ↦ hc j (by omega)) (fun j hj ↦ hb j (by omega))
    have hg := Effect.more (e := cell i) hf
      ((read ro hi (hc (n+1) le_rfl)).ne (Nat.succ_ne_zero _)) (hb n (by omega)) h
    rw [List.range_succ,List.map_append,List.map_append,List.prod_append,List.sum_append,
      List.map_singleton,List.map_singleton,List.prod_singleton,List.sum_singleton,mul_comm _ (factor n)]
    exact hg.mono (by change 4 + 1 + _ + _ ≤ _;omega)

theorem constant (hi : i < localSize a) (hf : localSize a + 2 ≤ half a)
    (states : ℕ → Data a) (factor : ℕ → ZMod 2)
    (hc : ∀ j ≤ n, Value (states j) i j)
    (hb : ∀ j < n, Effect x ro (states (j+1)) T (states j) (factor j)) :
    Effect (loop i x) ro (states n) (5*(n+1) + n*T)
      (states 0) (((List.range n).map factor).prod) := by
  simpa using run hi hf states (fun _ ↦ T) factor hc hb

end SuperlinearMcsp.WordBlock.VM.Countdown
