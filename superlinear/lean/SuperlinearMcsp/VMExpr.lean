/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMFragment

/-!
# VM expressions using a disjoint stack of temporary words
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM

open Code ProgramISA Fragment
open scoped Classical

variable {a i n m : ℕ} {ro s t u : Data a}

def localSize (a : ℕ) := 2 ^ (a-2)

theorem localSize_le (a : ℕ) : localSize a ≤ half a :=
  Nat.pow_le_pow_right (by decide) (by omega)

theorem localSize_le_word (a : ℕ) : localSize a ≤ 2 ^ a :=
  Nat.pow_le_pow_right (by decide) (by omega)

def localAddr (a x : ℕ) : Addr a := wordOfNat (a-1) (x % localSize a)

theorem localAddr_val (a x : ℕ) : (localAddr a x).val = x % localSize a :=
  word_val ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (localSize_le a))

theorem localAddr_small (a x : ℕ) : (localAddr a x).val < localSize a := by
  rw [localAddr_val]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem localAddr_eq (h : i < localSize a) : localAddr a i = wordOfNat (a-1) i := by
  rw [localAddr,Nat.mod_eq_of_lt h]

def maskLocal (a : ℕ) := wordOfNat a (localSize a - 1)

theorem masked (x : Word a) :
    lower (bitwise a .and x (maskLocal a)) = localAddr a x.val := by
  have hn := localSize_le_word a
  have hh : 0 < 2 ^ a := Nat.two_pow_pos _
  change wordOfNat _ (wordOfNat a (x.val &&& (wordOfNat a (localSize a - 1)).val)).val = _
  rw [word_val (by omega : localSize a - 1 < 2 ^ a),localSize,Nat.and_two_pow_sub_one_eq_mod,
    word_val ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le hn)]
  rfl

def AgreeBelow (n : ℕ) (s t : Data a) := ∀ j : Addr a, j.val < n → s j = t j

theorem AgreeBelow.refl (n : ℕ) (s : Data a) : AgreeBelow n s s := fun _ _ ↦ rfl
theorem AgreeBelow.trans (h : AgreeBelow n s t) (h' : AgreeBelow n t u) : AgreeBelow n s u :=
  fun i hi ↦ (h i hi).trans (h' i hi)
theorem AgreeBelow.symm (h : AgreeBelow n s t) : AgreeBelow n t s := fun i hi ↦ (h i hi).symm
theorem AgreeBelow.mono (h : AgreeBelow n s t) (hle : m ≤ n) : AgreeBelow m s t :=
  fun i hi ↦ h i (hi.trans_le hle)

theorem AgreeBelow.update (h : AgreeBelow n s t) {j : Addr a} (hj : n ≤ j.val) (v : Word a) :
    AgreeBelow n s (Function.update t j v) := by
  intro l hl
  have hne : l ≠ j := by intro e; rw [e] at hl; omega
  rw [Function.update_of_ne hne, h l hl]

inductive Binary where
  | plus | left | right | mask | join | xor
  deriving DecidableEq

def Binary.op : Binary → Op
  | .plus => .plus
  | .left => .shiftL
  | .right => .shiftR
  | .mask => .mask
  | .join => .join
  | .xor => .xor

def Binary.eval (op : Binary) (x y : Word a) : Word a :=
  match op with
  | .plus => ProgramISA.add a x y
  | .left => shift a .left x y
  | .right => shift a .right x y
  | .mask => bitwise a .and x y
  | .join => bitwise a .or x y
  | .xor => bitwise a .xor x y

inductive Expr where
  | const (x : ℕ)
  | read (ptr : Expr)
  | peek (ptr : Expr)
  | bin (op : Binary) (x y : Expr)
  deriving Inhabited

namespace Expr

def eval (ro s : Data a) : Expr → Word a
  | .const x => wordOfNat a x
  | .read p => s (localAddr a (eval ro s p).val)
  | .peek p => ro (lower (eval ro s p))
  | .bin op x y => op.eval (eval ro s x) (eval ro s y)

theorem congr (ro : Data a) (h : AgreeBelow (localSize a) s t) (e : Expr) :
    e.eval ro s = e.eval ro t := by
  induction e with
  | const => rfl
  | read p ih => rw [eval,eval,ih,h _ (localAddr_small _ _)]
  | peek p ih => rw [eval,eval,ih]
  | bin op x y ih jh => rw [eval,eval,ih,jh]

def temp (a n : ℕ) : Addr a := wordOfNat (a-1) n

theorem temp_val (hn : n < half a) : (temp a n).val = n := word_val hn

def depth : Expr → ℕ
  | .const _ => 1
  | .read p => max 2 p.depth
  | .peek p => p.depth
  | .bin _ x y => max x.depth (y.depth + 1)

theorem depth_pos (e : Expr) : 0 < e.depth := by
  induction e with
  | const => exact Nat.one_pos
  | read => rw [depth]; omega
  | peek _ ih => exact ih
  | bin => rw [depth]; omega

def cost : Expr → ℕ
  | .const _ => 1
  | .read p => p.cost + 3
  | .peek p => p.cost + 1
  | .bin _ x y => x.cost + y.cost + 1

def put (r : Addr a) (v : Word a) : Fragment a :=
  one ⟨.immediate,r,0,0,v⟩

def takeInput (r : Addr a) : Fragment a := one ⟨.peek,r,r,0,0⟩
def takeLocal (r : Addr a) : Fragment a := one ⟨.load,r,r,0,0⟩

def combine (op : Binary) (r y : Addr a) : Fragment a := one ⟨op.op,r,r,y,0⟩

def deref (a n : ℕ) : Fragment a :=
  let r := temp a n
  let l := temp a (n+1)
  put l (maskLocal a) ;;ᵥ combine .mask r l ;;ᵥ takeLocal r

def code (a : ℕ) : Expr → ℕ → Fragment a
  | .const x, n => put (temp a n) (wordOfNat a x)
  | .read p, n => code a p n ;;ᵥ deref a n
  | .peek p, n => code a p n ;;ᵥ takeInput (temp a n)
  | .bin op x y, n =>
    (code a x n ;;ᵥ code a y (n+1)) ;;ᵥ combine op (temp a n) (temp a (n+1))

theorem size (a : ℕ) (e : Expr) (n : ℕ) : (e.code a n).size = e.cost := by
  induction e generalizing n with
  | const => rfl
  | read _ ih => rw [code,cost,← ih n]; rfl
  | peek _ ih => rw [code,cost,← ih n]; rfl
  | bin _ _ _ ih jh => rw [code,cost,← ih n,← jh (n+1)]; rfl

theorem put_runs (ro s : Data a) (r : Addr a) (v : Word a) :
    (put r v).Runs ro s 1 (fun t ↦ t = Function.update s r v) :=
  Fragment.step _ (by intro h; cases h) (by intro h; cases h) rfl

theorem combine_runs (ro s : Data a) (op : Binary) (r y : Addr a) :
    (combine op r y).Runs ro s 1 (fun t ↦ t = Function.update s r (op.eval (s r) (s y))) := by
  cases op <;> exact Fragment.step _ (by intro h; cases h) (by intro h; cases h) rfl

theorem input_runs (ro s : Data a) (r : Addr a) :
    (takeInput r).Runs ro s 1 (fun t ↦ t = Function.update s r (ro (lower (s r)))) :=
  Fragment.step _ (by intro h; cases h) (by intro h; cases h) rfl

theorem local_runs (ro s : Data a) (r : Addr a) :
    (takeLocal r).Runs ro s 1 (fun t ↦ t = Function.update s r (s (lower (s r)))) :=
  Fragment.step _ (by intro h; cases h) (by intro h; cases h) rfl

def Result (n : ℕ) (s : Data a) (v : Word a) (t : Data a) := AgreeBelow n s t ∧ t (temp a n) = v

theorem deref_runs (ro : Data a) (hs : localSize a ≤ n) (hn : n+1 < half a)
    {v : Word a} (h : Result n s v t) :
    (deref a n).Runs ro t 3 (Result n s (s (localAddr a v.val))) := by
  have ht := temp_val (show n < half a by omega)
  have hl := temp_val hn
  have hne : temp a n ≠ temp a (n+1) := by
    intro he
    rw [he,hl] at ht
    omega
  apply (put_runs ro t (temp a (n+1)) (maskLocal a)).then_run (U := 2)
  rintro _ rfl
  apply (combine_runs ro _ .mask (temp a n) (temp a (n+1))).then_run (U := 1)
  rintro _ rfl
  apply (local_runs ro _ (temp a n)).map
  intro u hu
  subst u
  simp only [Function.update_self,Function.update_of_ne hne,h.2,Binary.eval,masked]
  have h' := (h.1.update (j := temp a (n+1)) (by omega) (maskLocal a)).update
    (j := temp a n) (by omega) (bitwise a .and v (maskLocal a))
  exact ⟨h'.update (by omega) _,by rw [Function.update_self]; exact (h' _ ((localAddr_small a v.val).trans_le hs)).symm⟩

theorem run (e : Expr) (ro s : Data a) (hs : localSize a ≤ n) (hn : n+e.depth ≤ half a) :
    (e.code a n).Runs ro s e.cost (Result n s (e.eval ro s)) := by
  have ht := temp_val (show n < half a by have := depth_pos e; omega)
  induction e generalizing n s with
  | const v =>
    exact (put_runs ro s (temp a n) (wordOfNat a v)).map (by
      rintro _ rfl
      exact ⟨(AgreeBelow.refl _ s).update (by omega) _,Function.update_self _ _ _⟩)
  | read p ih =>
    rw [depth] at hn
    rw [code,cost,eval]
    apply (ih s hs (by omega) ht).then_run
    intro t h
    exact deref_runs ro hs (by omega) h
  | peek p ih =>
    rw [depth] at hn
    rw [code,cost,eval]
    apply (ih s hs hn ht).then_run
    intro t h
    apply (input_runs ro t (temp a n)).map
    rintro _ rfl
    exact ⟨h.1.update (by omega) _,by rw [Function.update_self,h.2]⟩
  | bin op x y ih jh =>
    rw [depth] at hn
    rw [code,cost,eval]
    have hu := temp_val (show n+1 < half a by have := depth_pos y;omega)
    apply Runs.then_run (Q := fun t ↦ Result n s (x.eval ro s) t ∧
      t (temp a (n+1)) = y.eval ro s)
    · apply (ih s hs (by omega) ht).then_run
      intro t h
      apply (jh t (by omega) (by omega) hu).map
      intro u g
      have hh := g.1 (temp a n) (by omega)
      exact ⟨⟨h.1.trans (g.1.mono (by omega)), hh.symm.trans h.2⟩,
        g.2.trans (congr ro (h.1.mono hs).symm _)⟩
    · intro t h
      apply (combine_runs ro t op (temp a n) (temp a (n+1))).map
      rintro _ rfl
      exact ⟨h.1.1.update (by omega) _,by rw [Function.update_self,h.1.2,h.2]⟩

end Expr

end SuperlinearMcsp.WordBlock.VM
