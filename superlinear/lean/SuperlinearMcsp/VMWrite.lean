/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMShortRecords
import SuperlinearMcsp.VMExternal

/-!
# Dynamic stores used by the short-record postpass

This file isolates the small, reusable Hoare rule for an assignment whose
destination is itself computed by a VM expression.  The row writer uses this
rule for cache cells, source indirections, and the shared-stream length table.
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment Code WordRead
open LaterScale PrimeScale VerifierSize PreparedInput IndexLanguage LayoutFit Accounting
open scoped Classical

variable {a D N M g k base frames W : ℕ}

structure CodeRows (D N M : ℕ) where
  cache : Fin N → Expr
  ptr : Fin N → Fin (D - 1) → Expr
  len : Fin M → Expr
  ext : Fin N → Expr
  bit : Fin N → Expr

def empty : Fragment a where
  size := 0
  emit _ _ := []
  size_eq _ _ := rfl

def serial : List (Fragment a) → Fragment a
  | [] => empty
  | x :: xs => x ;;ᵥ serial xs

theorem serial_size (xs : List (Fragment a)) : (serial xs).size = (xs.map Fragment.size).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x.size + (serial xs).size = x.size + (xs.map Fragment.size).sum
    exact congrArg (fun z => x.size + z) ih

theorem seq_assoc (x y z : Fragment a) :
    (x ;;ᵥ y) ;;ᵥ z = x ;;ᵥ (y ;;ᵥ z) := by
  cases x
  cases y
  cases z
  simp [Fragment.seq, Nat.add_assoc, Nat.mul_add, List.append_assoc]

theorem serial_prefix_effect (ts : List ℕ) (code : List (Fragment a))
    (suffix : Fragment a) (ro initial final : Data a) (states : ℕ → Data a)
    (T : ℕ) (hstart : states 0 = initial) (hlen : code.length = ts.length)
    (hstep : ∀ i (hi : i < code.length),
      Effect (code[i]'hi) ro (states i) (ts[i]'(by omega)) (states (i+1)) 1)
    (htail : Effect suffix ro (states code.length) T final 1) :
    Effect ((serial code) ;;ᵥ suffix) ro initial (ts.sum + T) final 1 := by
  induction code generalizing ts suffix initial final states T with
  | nil =>
      cases ts with
      | nil =>
          have hstart' : states 0 = initial := hstart
          simpa [serial, empty, Fragment.seq, hstart'] using htail
      | cons t ts => simp at hlen
  | cons x xs ih =>
      cases ts with
      | nil => simp at hlen
      | cons t ts =>
          have hheadR := hstep 0 (by simp)
          have hhead : Effect x ro initial t (states 1) 1 := by
            simpa [hstart] using hheadR
          have htailLen : xs.length = ts.length := by simpa using hlen
          have htailStep (i : ℕ) (hi : i < xs.length) :
              Effect (xs[i]'hi) ro (states (i+1)) (ts[i]'(by omega))
                (states (i+1+1)) 1 := by
            have hh := hstep (i+1) (by simp [List.length_cons]; omega)
            simpa using hh
          have hrec := ih ts suffix (states 1) final (fun i => states (i+1)) T
            rfl htailLen htailStep (by simpa using htail)
          have h := hhead.prepend hrec
          have hassoc : (serial (x :: xs) ;;ᵥ suffix) =
              x ;;ᵥ (serial xs ;;ᵥ suffix) := by
            simp only [serial]
            exact seq_assoc x (serial xs) suffix
          rw [hassoc]
          simpa [serial, Nat.add_assoc] using h

def fieldExpr (d frames rowOffset slot : ℕ) : Expr :=
  bin .plus (.const (frames + slot + 2 ^ Rank.shift d * (rowOffset + 1)))
    (bin .left (cell 8) (.const (Rank.shift d)))

def incrementRow : Fragment a :=
  Expr.assignCode a (.const 8) (bin .plus (cell 8) (.const 1))

def decrementRows : Fragment a := Countdown.decrement a 9

def setRemaining (n : ℕ) : Fragment a := Expr.assignCode a (.const 9) (.const n)

def startColumn (n : ℕ) : Fragment a :=
  Expr.assignCode a (.const 8) (.const 0) ;;ᵥ setRemaining n

def lengthBody (g base : ℕ) (c : CodeRows D N M) (b : Fin M) : Fragment a :=
  (Expr.assignCode a (bin .plus (.const (base + 2 ^ g * b.val)) (cell 8)) (c.len b) ;;ᵥ
    incrementRow) ;;ᵥ decrementRows

def lengthColumn (g base : ℕ) (c : CodeRows D N M) (b : Fin M) : Fragment a :=
  startColumn (2 ^ g) ;;ᵥ
    Countdown.loop 9 (lengthBody g base c b)

/-- Ascending row-index form of the countdown loop theorem. `states i` is the
state after `i` rows, so register 9 contains `n-i`. -/
theorem scan_run (body : Fragment a) (n : ℕ)
    (ro : Data a) (states : ℕ → Data a) (T : ℕ)
    (hlocal : 10 ≤ localSize a) (hstack : localSize a + 2 ≤ half a)
    (hc : ∀ i ≤ n, Countdown.Value (states i) 9 (n-i))
    (hb : ∀ i < n, Effect body ro (states i) T (states (i+1)) 1) :
    Effect (Countdown.loop 9 body) ro (states 0) (5*(n+1) + n*T) (states n) 1 := by
  let rev : ℕ → Data a := fun j => states (n-j)
  have hcr : ∀ j ≤ n, Countdown.Value (rev j) 9 j := by
    intro j hj
    have hidx : n - (n-j) = j := by omega
    simpa [rev, hidx] using hc (n-j) (by omega)
  have hbr : ∀ j < n, Effect body ro (rev (j+1)) T (rev j) 1 := by
    intro j hj
    have h := hb (n-j-1) (by omega)
    have hidx₁ : n - (j+1) = n-j-1 := by omega
    have hidx₂ : n-j-1+1 = n-j := by omega
    simpa [rev, hidx₁, hidx₂] using h
  have h := Countdown.constant (ro := ro) (x := body) (i := 9) (n := n)
    (by omega) hstack rev (fun _ => 1) hcr hbr
  simpa [rev, Countdown.loop] using h

theorem scan_run_variable (body : Fragment a) (n : ℕ)
    (ro : Data a) (states : ℕ → Data a) (time : ℕ → ℕ)
    (hlocal : 10 ≤ localSize a) (hstack : localSize a + 2 ≤ half a)
    (hc : ∀ i ≤ n, Countdown.Value (states i) 9 (n-i))
    (hb : ∀ i < n, Effect body ro (states i) (time i) (states (i+1)) 1) :
    Effect (Countdown.loop 9 body) ro (states 0)
      (5*(n+1) + ((List.range n).map fun j => time (n-j-1)).sum) (states n) 1 := by
  let rev : ℕ → Data a := fun j => states (n-j)
  let revTime : ℕ → ℕ := fun j => time (n-j-1)
  have hcr : ∀ j ≤ n, Countdown.Value (rev j) 9 j := by
    intro j hj
    have hidx : n - (n-j) = j := by omega
    simpa [rev, hidx] using hc (n-j) (by omega)
  have hbr : ∀ j < n, Effect body ro (rev (j+1)) (revTime j) (rev j) 1 := by
    intro j hj
    have h := hb (n-j-1) (by omega)
    have hidx₁ : n - (j+1) = n-j-1 := by omega
    have hidx₂ : n-j-1+1 = n-j := by omega
    simpa [rev, revTime, hidx₁, hidx₂] using h
  have h := Countdown.run (ro := ro) (x := body) (i := 9) (n := n)
    (by omega) hstack rev revTime (fun _ => 1) hcr hbr
  simpa [rev, revTime, Countdown.loop] using h

theorem column_effect (body : Fragment a) (n : ℕ)
    (ro s : Data a) (states : ℕ → Data a) (T : ℕ)
    (hlocal : 10 ≤ localSize a) (hstack : localSize a + 3 ≤ half a)
    (hn : n < 2^a)
    (hinit : Expr.set (Expr.set s 8 0) 9 n = states 0)
    (hc : ∀ i ≤ n, Countdown.Value (states i) 9 (n-i))
    (hb : ∀ i < n, Effect body ro (states i) T (states (i+1)) 1) :
    Effect (startColumn n ;;ᵥ Countdown.loop 9 body) ro s
      (5*(n+1) + 10 + n*T) (states n) 1 := by
  have hreset : Effect (Expr.assignCode a (.const 8) (.const 0)) ro s 5
      (Expr.set s 8 0) 1 :=
    Expr.write (by omega) (Gives.constant ro s (Nat.two_pow_pos a))
      (by simpa [Expr.assignDepth, Expr.depth] using hstack)
  have hcount : Effect (setRemaining n) ro (Expr.set s 8 0) 5
      (Expr.set (Expr.set s 8 0) 9 n) 1 := by
    unfold setRemaining
    exact Expr.write (by omega) (Gives.constant ro _ hn)
      (by simpa [Expr.assignDepth, Expr.depth] using hstack)
  have hinitEffect := hreset.prepend hcount
  have hscan := scan_run body n ro states T hlocal (by omega) hc hb
  have heq : Expr.set (Expr.set s 8 0) 9 n = states 0 := hinit
  rw [← heq] at hscan
  have h := hinitEffect.append hscan
  have htime : 10 + (5*(n+1) + n*T) = 5*(n+1) + 10 + n*T := by omega
  rw [htime] at h
  simpa [startColumn, setRemaining] using h

theorem column_effect_variable (body : Fragment a) (n : ℕ)
    (ro s : Data a) (states : ℕ → Data a) (time : ℕ → ℕ)
    (hlocal : 10 ≤ localSize a) (hstack : localSize a + 3 ≤ half a)
    (hn : n < 2^a)
    (hinit : Expr.set (Expr.set s 8 0) 9 n = states 0)
    (hc : ∀ i ≤ n, Countdown.Value (states i) 9 (n-i))
    (hb : ∀ i < n, Effect body ro (states i) (time i) (states (i+1)) 1) :
    Effect (startColumn n ;;ᵥ Countdown.loop 9 body) ro s
      (5*(n+1) + 10 + ((List.range n).map fun j => time (n-j-1)).sum)
      (states n) 1 := by
  have hreset : Effect (Expr.assignCode a (.const 8) (.const 0)) ro s 5
      (Expr.set s 8 0) 1 :=
    Expr.write (by omega) (Gives.constant ro s (Nat.two_pow_pos a))
      (by simpa [Expr.assignDepth, Expr.depth] using hstack)
  have hcount : Effect (setRemaining n) ro (Expr.set s 8 0) 5
      (Expr.set (Expr.set s 8 0) 9 n) 1 := by
    unfold setRemaining
    exact Expr.write (by omega) (Gives.constant ro _ hn)
      (by simpa [Expr.assignDepth, Expr.depth] using hstack)
  have hinitEffect := hreset.prepend hcount
  have hscan := scan_run_variable body n ro states time hlocal (by omega) hc hb
  rw [← hinit] at hscan
  have h := hinitEffect.append hscan
  have htime : 10 + (5*(n+1) + ((List.range n).map fun j => time (n-j-1)).sum) =
      5*(n+1) + 10 + ((List.range n).map fun j => time (n-j-1)).sum := by omega
  rw [htime] at h
  simpa [startColumn, setRemaining] using h

theorem lengthBody_effect (g base : ℕ) (c : CodeRows D N M) (b : Fin M)
    (ro s : Data a) (i rem value : ℕ)
    (hlocal : 10 ≤ localSize a)
    (hbase : 10 ≤ base)
    (h8 : Countdown.Value s 8 i)
    (h9 : Countdown.Value s 9 (rem+1))
    (hval : Gives ro s (c.len b) value)
    (hnext : i+1 < 2^a)
    (haddr : base + 2^g*b.val + i < localSize a)
    (hstackExpr : localSize a + Expr.assignDepth
      (bin .plus (.const (base + 2^g*b.val)) (cell 8)) (c.len b) ≤ half a)
    (hstack : localSize a + 3 ≤ half a) :
    Effect (lengthBody (a := a) g base c b) ro s
      ((bin .plus (.const (base + 2^g*b.val)) (cell 8)).cost + (c.len b).cost + 23)
      (Expr.set (Expr.set
        (Expr.assign ro s (bin .plus (.const (base + 2^g*b.val)) (cell 8)) (c.len b))
        8 (i+1)) 9 rem) 1 := by
  let p := bin .plus (.const (base + 2^g*b.val)) (cell 8)
  have h8local : 8 < localSize a := by omega
  have h9local : 9 < localSize a := by omega
  have hconst : Gives ro s (.const (base + 2^g*b.val)) (base + 2^g*b.val) :=
    Gives.constant ro s (by
      have := haddr
      exact lt_of_lt_of_le (by omega) (localSize_le_word a))
  have hcell := Countdown.read ro h8local h8
  have hsum : base + 2^g*b.val+i < 2^a :=
    lt_of_lt_of_le haddr (localSize_le_word a)
  have hp : Gives ro s p (base + 2^g*b.val+i) := hconst.add hcell hsum
  let addr := base + 2^g*b.val+i
  have haddr' : addr < localSize a := by simpa [addr] using haddr
  have haddrLow : 10 ≤ addr := by dsimp [addr]; omega
  have hu : Expr.assign ro s p (c.len b) =
      Function.update s (wordOfNat (a-1) addr) (wordOfNat a value) := by
    rw [Expr.assign, hp.word]
    have hv : (wordOfNat a addr).val = addr := word_val (haddr.trans_le (localSize_le_word a))
    rw [hv, localAddr_eq haddr, hval.word]
  have hneq8 : wordOfNat (a-1) addr ≠ wordOfNat (a-1) 8 := by
    intro he
    have := congrArg Fin.val he
    rw [word_val (haddr'.trans_le (localSize_le a)), word_val (h8local.trans_le (localSize_le a))] at this
    omega
  have hneq9 : wordOfNat (a-1) addr ≠ wordOfNat (a-1) 9 := by
    intro he
    have := congrArg Fin.val he
    rw [word_val (haddr'.trans_le (localSize_le a)), word_val (h9local.trans_le (localSize_le a))] at this
    omega
  have h8' : Countdown.Value (Expr.assign ro s p (c.len b)) 8 i := by
    rw [Countdown.Value, hu, Function.update_of_ne hneq8.symm]
    exact h8
  have h9' : Countdown.Value (Expr.assign ro s p (c.len b)) 9 (rem+1) := by
    rw [Countdown.Value, hu, Function.update_of_ne hneq9.symm]
    exact h9
  have hplus : Gives ro (Expr.assign ro s p (c.len b))
      (bin .plus (cell 8) (.const 1)) (i+1) := by
    have h := Countdown.read ro h8local h8'
    have hone : Gives ro (Expr.assign ro s p (c.len b)) (.const 1) 1 :=
      Gives.constant ro _ (by
        have ha : 1 ≤ a := by
          by_contra hn
          have hz : a = 0 := by omega
          subst a
          norm_num [localSize] at hlocal
        exact lt_of_lt_of_le (by decide : 1 < 2^1)
          (Nat.pow_le_pow_right (by decide : 0 < 2) ha))
    have hiLt : i < 2^a := by
      calc
        i = (s (wordOfNat (a-1) 8)).val := h8.symm
        _ < 2^a := (s (wordOfNat (a-1) 8)).isLt
    exact h.add hone hnext
  have hinc : Effect incrementRow ro (Expr.assign ro s p (c.len b)) 10
      (Expr.set (Expr.assign ro s p (c.len b)) 8 (i+1)) 1 := by
    simpa [incrementRow, Expr.assign_size, Expr.cost, Expr.cell, Expr.read] using
      (Expr.write h8local hplus (by
        simpa [Expr.assignDepth, Expr.depth, Expr.cell] using hstack))
  have h9'' : Countdown.Value
      (Expr.set (Expr.assign ro s p (c.len b)) 8 (i+1)) 9 (rem+1) :=
    Countdown.other h9' (i+1) h9local h8local (by decide)
  have hdec : Effect decrementRows ro
      (Expr.set (Expr.assign ro s p (c.len b)) 8 (i+1)) 10
      (Expr.set (Expr.set (Expr.assign ro s p (c.len b)) 8 (i+1)) 9 rem) 1 :=
    Countdown.tick ro h9local h9'' hstack
  have hfirst : Effect (Expr.assignCode a p (c.len b)) ro s
      (p.cost + (c.len b).cost + 3) (Expr.assign ro s p (c.len b)) 1 :=
    Effect.write p (c.len b) ro s (by simpa [p] using hstackExpr)
  have h := hfirst.prepend hinc
  have h := h.append hdec
  simpa [lengthBody, p, incrementRow, decrementRows, Nat.add_assoc] using h

theorem lengthColumn_effect (g base : ℕ) (c : CodeRows D N M) (b : Fin M)
    (ro s : Data a) (states : ℕ → Data a) (T : ℕ)
    (hlocal : 10 ≤ localSize a) (hstack : localSize a + 3 ≤ half a)
    (hq : 2^g < 2^a)
    (hinit : Expr.set (Expr.set s 8 0) 9 (2^g) = states 0)
    (hc : ∀ i ≤ 2^g, Countdown.Value (states i) 9 (2^g-i))
    (hb : ∀ i < 2^g, Effect (lengthBody (a := a) g base c b) ro
      (states i) T (states (i+1)) 1) :
    Effect (lengthColumn (a := a) g base c b) ro s
      (5*(2^g+1) + 10 + 2^g*T) (states (2^g)) 1 := by
  have hreset : Effect (Expr.assignCode a (.const 8) (.const 0)) ro s 5
      (Expr.set s 8 0) 1 :=
    Expr.write (by omega) (Gives.constant ro s (Nat.two_pow_pos a))
      (by simpa [Expr.assignDepth, Expr.depth] using hstack)
  have hcount : Effect (setRemaining (2^g)) ro (Expr.set s 8 0) 5
      (Expr.set (Expr.set s 8 0) 9 (2^g)) 1 := by
    unfold setRemaining
    exact Expr.write (by omega) (Gives.constant ro _ hq)
      (by simpa [Expr.assignDepth, Expr.depth] using hstack)
  have hinitEffect := hreset.prepend hcount
  have hscan := scan_run (lengthBody (a := a) g base c b) (2^g) ro states T
    hlocal (by omega) hc hb
  have hscan' : Effect (Countdown.loop 9 (lengthBody (a := a) g base c b)) ro
      (states 0) (5*(2^g+1) + 2^g*T) (states (2^g)) 1 := by
    simpa [Countdown.loop] using hscan
  have heq : Expr.set (Expr.set s 8 0) 9 (2^g) = states 0 := hinit
  rw [← heq] at hscan'
  have h := hinitEffect.append hscan'
  have htime : 10 + (5*(2^g+1) + 2^g*T) = 5*(2^g+1) + 10 + 2^g*T := by omega
  rw [htime] at h
  simpa [lengthColumn, startColumn, setRemaining] using h

def groupCount (N g : ℕ) := N * 2 ^ g
def externalBase (W base : ℕ) := base - W
def indirectBase (W N g base : ℕ) := base - W - groupCount N g

def groupBody (D N g k base frames W : ℕ) (c : CodeRows D N M) (b : Fin N) : Fragment a :=
  let rowOffset := 2 ^ g * b.val
  let l := bin .plus (.const (indirectBase W N g base + rowOffset)) (cell 8)
  let p := cell 11
  let cache := Expr.assignCode a (fieldExpr D frames rowOffset 0) (c.cache b)
  let extPort := Expr.assignCode a (fieldExpr D frames rowOffset 1) l
  let shared := serial (List.ofFn fun j : Fin (D - 1) =>
    Expr.assignCode a (fieldExpr D frames rowOffset (j.val + 2)) (c.ptr b j))
  let indirect := Expr.assignCode a l p
  let setP := Expr.assignCode a (.const 13) p
  let setLen := Expr.assignCode a (.const 14) (c.ext b)
  let used := bin .right (bin .plus (cell 14) (.const (a - 1))) (.const k)
  let advance := Expr.assignCode a (.const 11) (bin .plus (cell 11) used)
  cache ;;ᵥ extPort ;;ᵥ shared ;;ᵥ indirect ;;ᵥ setP ;;ᵥ setLen ;;ᵥ
    External.pack k 13 14 (c.bit b) ;;ᵥ advance ;;ᵥ incrementRow ;;ᵥ decrementRows

def sharedPtrCode (D g frames : ℕ) (c : CodeRows D N M) (b : Fin N) :
    List (Fragment a) :=
  List.ofFn fun j : Fin (D-1) =>
    Expr.assignCode a (fieldExpr D frames (2^g*b.val) (j.val+2)) (c.ptr b j)

def sharedPtrTimes (D g frames : ℕ) (c : CodeRows D N M) (b : Fin N) : List ℕ :=
  List.ofFn fun j : Fin (D-1) =>
    (fieldExpr D frames (2^g*b.val) (j.val+2)).cost + (c.ptr b j).cost + 3

def sharedPtrState (D g frames : ℕ) (c : CodeRows D N M) (b : Fin N)
    (ro start : Data a) : ℕ → Data a
  | 0 => start
  | r+1 =>
      if h : r < D-1 then
        Expr.assign ro (sharedPtrState D g frames c b ro start r)
          (fieldExpr D frames (2^g*b.val) (r+2)) (c.ptr b ⟨r,h⟩)
      else sharedPtrState D g frames c b ro start r

def groupColumn (D N g k base frames W : ℕ) (c : CodeRows D N M) (b : Fin N) : Fragment a :=
  startColumn (2 ^ g) ;;ᵥ
    Countdown.loop 9 (groupBody D N g k base frames W c b)

theorem groupColumn_effect_of_rows (D N g k base frames W : ℕ)
    (c : CodeRows D N M) (b : Fin N) (ro s : Data a)
    (states : ℕ → Data a) (time : ℕ → ℕ)
    (hlocal : 10 ≤ localSize a) (hstack : localSize a + 3 ≤ half a)
    (hq : 2^g < 2^a)
    (hinit : Expr.set (Expr.set s 8 0) 9 (2^g) = states 0)
    (hc : ∀ i ≤ 2^g, Countdown.Value (states i) 9 (2^g-i))
    (hb : ∀ i < 2^g, Effect (groupBody (a := a) D N g k base frames W c b) ro
      (states i) (time i) (states (i+1)) 1) :
    Effect (groupColumn (a := a) D N g k base frames W c b) ro s
      (5*(2^g+1) + 10 + ((List.range (2^g)).map fun j => time (2^g-j-1)).sum)
      (states (2^g)) 1 := by
  simpa [groupColumn] using column_effect_variable
    (groupBody (a := a) D N g k base frames W c b) (2^g) ro s states time
    hlocal hstack hq hinit hc hb

/-- Complete writer code. Columns are unrolled; each column scans the `2^g`
rows with register 8 as its local zero-based index and register 9 as countdown. -/
def run (D N M g k base frames W a : ℕ) (c : CodeRows D N M) : Fragment a :=
  let q := 2 ^ g
  let init := serial [
    Expr.assignCode a (.const 0) (.const (M*q)),
    Expr.assignCode a (.const 1) (.const base),
    Expr.assignCode a (.const 2) (.const (base + M*q)),
    Expr.assignCode a (.const 3) (.const (base + 2*M*q)),
    Expr.assignCode a (.const 11) (.const (externalBase W base)),
    Expr.assignCode a (.const 8) (.const 0),
    Expr.assignCode a (.const 9) (.const 0)]
  let lens := serial ((List.ofFn fun b : Fin M => lengthColumn g base c b))
  let startRows := Expr.assignCode a (.const 8) (.const 0)
  let groups := serial ((List.ofFn fun b : Fin N => groupColumn D N g k base frames W c b))
  let finish := Expr.assignCode a (.const 8) (.const (N*q))
  ((((init ;;ᵥ lens) ;;ᵥ startRows) ;;ᵥ groups) ;;ᵥ finish)

def RangeAgree (lo hi : ℕ) (s t : Data a) : Prop :=
  ∀ j : Addr a, lo ≤ j.val → j.val < hi → s j = t j

def externalBits (w : Wiring) (f : Control.Format) (q : ℕ) : Bits :=
  packetStream f.positions (w.packet (.external q))

/-- Pointwise correctness and layout hypotheses for the unrolled writer. The
expression obligations are only value and depth facts; the program/loop proof
is uniform in the concrete formulas supplied in `CodeRows`. -/
structure Spec (D N M g k base frames W a : ℕ) (f : Control.Format)
    (w : Wiring) (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop) where
  frameStart : ℕ
  inv_stable : ∀ ⦃s t⦄, Inv s → RangeAgree 16 frameStart s t → Inv t
  valid : w.Valid f
  groups : w.groups.length = N * 2 ^ g
  shared : w.shared.length = M * 2 ^ g
  external : w.external.length = N * 2 ^ g
  dim_pos : 1 ≤ D
  endpoints : ∀ q, q < N * 2 ^ g → (Rank.item w q).endpoints.length = D
  external_endpoint : ∀ q (hq : q < N * 2 ^ g),
    ((Rank.item w q).endpoints[0]'(by rw [endpoints q hq]; omega)).source = .external q
  idx : ℕ → Fin (D - 1) → ℕ
  shared_endpoint : ∀ q (hq : q < N * 2 ^ g) (j : Fin (D - 1)),
    ((Rank.item w q).endpoints[j.val + 1]'(by rw [endpoints q hq]; omega)).source = .shared (idx q j)
  idx_bound : ∀ q, q < N * 2 ^ g → ∀ j : Fin (D - 1), idx q j < w.shared.length
  width : wordWidth k = a
  low : 16 ≤ frameStart
  frameStart_le_frames : frameStart ≤ frames
  prefix_bound : frameStart ≤ indirectBase W N g base
  base_low : 10 ≤ base
  base_upper : ℕ
  base_bound : base ≤ base_upper
  frame_bound : ∀ b : Fin N, ∀ i : Fin (2 ^ g), ∀ slot, slot ≤ D →
    Rank.field D frames (i.val + 2 ^ g * b.val + 1) slot < indirectBase W N g base
  stop_bound : StreamStage.stop base k w f ≤ localSize a
  ext_words : (List.ofFn fun q : Fin (N * 2 ^ g) =>
    Timeout.blocks k (externalBits w f q.val).length).sum ≤ W
  shared_q_bound : ∀ b : Fin M, ∀ i : Fin (2 ^ g),
    i.val + 2 ^ g * b.val < w.shared.length
  cache : ∀ (b : Fin N) (i : Fin (2 ^ g)) (s : Data a), Inv s →
    Countdown.Value s 8 i.val →
    Gives ro s (c.cache b)
      (RankedLeaves.cached f (Evaluator.group
        (Rank.item w (i.val + 2 ^ g * b.val)).short
        (w.inputs (Rank.item w (i.val + 2 ^ g * b.val)))))
  ptr_value : ∀ (b : Fin N) (i : Fin (2 ^ g)) (j : Fin (D - 1)) (s : Data a),
    Inv s → Countdown.Value s 8 i.val →
    Gives ro s (c.ptr b j)
      (StreamStage.ptr base w + idx (i.val + 2 ^ g * b.val) j)
  len_value : ∀ (b : Fin M) (i : Fin (2 ^ g)) (s : Data a), Inv s →
    Countdown.Value s 8 i.val →
    Gives ro s (c.len b)
      (packetStreamLength f.positions
        (w.shared[i.val + 2 ^ g * b.val]'(shared_q_bound b i)))
  ext_value : ∀ (b : Fin N) (i : Fin (2 ^ g)) (s : Data a), Inv s →
    Countdown.Value s 8 i.val →
    Gives ro s (c.ext b) (externalBits w f (i.val + 2 ^ g * b.val)).length
  bit_value : ∀ (b : Fin N) (i : Fin (2 ^ g)) (r : ℕ) (s : Data a),
    Inv s → Countdown.Value s 8 i.val →
    (hr : r < (externalBits w f (i.val + 2 ^ g * b.val)).length) →
    Countdown.Value s 15 r →
    Gives ro s (c.bit b) ((externalBits w f (i.val + 2 ^ g * b.val))[r]'hr).toNat

theorem layout_bounds (f : Control.Format) (w : Wiring) (c : CodeRows D N M)
    (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv) :
    16 ≤ indirectBase W N g base ∧
    indirectBase W N g base + groupCount N g = externalBase W base ∧
    externalBase W base + W = base ∧
    base + w.shared.length ≤ localSize a := by
  have hstart : 16 ≤ indirectBase W N g base := S.low.trans S.prefix_bound
  have hbaseW : W + groupCount N g ≤ base := by
    unfold indirectBase at hstart
    omega
  have hend1 : indirectBase W N g base + groupCount N g = externalBase W base := by
    have hle : groupCount N g ≤ base-W := by omega
    unfold indirectBase externalBase
    exact Nat.sub_add_cancel hle
  have hend2 : externalBase W base + W = base := by
    have hle : W ≤ base := by omega
    unfold externalBase
    exact Nat.sub_add_cancel hle
  have hfit : base + w.shared.length ≤ localSize a := by
    have hs := S.stop_bound
    unfold StreamStage.stop StreamStage.buf StreamStage.ptr at hs
    rw [S.shared] at hs ⊢
    omega
  exact ⟨hstart, hend1, hend2, hfit⟩

structure ExprCostBound (U : ℕ) (c : CodeRows D N M) : Prop where
  cache : ∀ b, (c.cache b).cost ≤ U
  ptr : ∀ b j, (c.ptr b j).cost ≤ U
  len : ∀ b, (c.len b).cost ≤ U
  ext : ∀ b, (c.ext b).cost ≤ U
  bit : ∀ b, (c.bit b).cost ≤ U

def externalBitTotal (N g : ℕ) (f : Control.Format) (w : Wiring) : ℕ :=
  (List.ofFn fun q : Fin (N * 2^g) => (externalBits w f q.val).length).sum

def externalBlockList (N g k : ℕ) (f : Control.Format) (w : Wiring) : List ℕ :=
  List.ofFn fun q : Fin (N * 2^g) => Timeout.blocks k (externalBits w f q.val).length

def externalBlockPrefix (N g k : ℕ) (f : Control.Format) (w : Wiring) (q : ℕ) : ℕ :=
  ((externalBlockList N g k f w).take q).sum

theorem group_row_memory (f : Control.Format) (w : Wiring) (c : CodeRows D N M)
    (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (q : Fin (N * 2^g)) :
    16 ≤ externalBase W base + externalBlockPrefix N g k f w q.val ∧
    externalBase W base + externalBlockPrefix N g k f w q.val +
      Timeout.blocks k (externalBits w f q.val).length ≤ base ∧
    indirectBase W N g base + q.val < externalBase W base := by
  have hlayout := layout_bounds f w c ro Inv S
  have hq : q.val < (externalBlockList N g k f w).length := by
    simp [externalBlockList]
  have hcurrent : (externalBlockList N g k f w)[q.val]'hq =
      Timeout.blocks k (externalBits w f q.val).length := by
    simp [externalBlockList]
  have hprefix : externalBlockPrefix N g k f w q.val +
      Timeout.blocks k (externalBits w f q.val).length ≤ W := by
    have hsum : (externalBlockList N g k f w).sum ≤ W := S.ext_words
    have hsplit : ((externalBlockList N g k f w).take q.val).sum +
        (externalBlockList N g k f w)[q.val]'hq ≤
        (externalBlockList N g k f w).sum := by
      let xs := externalBlockList N g k f w
      have htake : (xs.take q.val).sum + xs[q.val]'hq = (xs.take (q.val+1)).sum := by
        exact (List.sum_take_succ xs q.val hq).symm
      have hsplit : (xs.take (q.val+1)).sum + (xs.drop (q.val+1)).sum = xs.sum := by
        rw [← List.sum_append, List.take_append_drop]
      rw [htake, ← hsplit]
      omega
    change ((externalBlockList N g k f w).take q.val).sum +
      Timeout.blocks k (externalBits w f q.val).length ≤ W
    rw [← hcurrent]
    exact hsplit.trans hsum
  have hbaseCap : externalBase W base + W = base := hlayout.2.2.1
  constructor
  · have := hlayout.1
    omega
  constructor
  · calc
      externalBase W base + externalBlockPrefix N g k f w q.val +
          Timeout.blocks k (externalBits w f q.val).length
          ≤ externalBase W base + W := by omega
      _ = base := hbaseCap
  · have hq' : q.val < groupCount N g := q.isLt
    calc
      indirectBase W N g base + q.val <
          indirectBase W N g base + groupCount N g := Nat.add_lt_add_left hq' _
      _ = externalBase W base := hlayout.2.1

theorem fieldExpr_gives (f : Control.Format) (w : Wiring) (c : CodeRows D N M)
    (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (b : Fin N) (i : Fin (2^g)) (slot : ℕ) (s : Data a)
    (h8 : Countdown.Value s 8 i.val) (hslot : slot ≤ D) :
    Gives ro s (fieldExpr D frames (2^g*b.val) slot)
      (Rank.field D frames (i.val + 2^g*b.val + 1) slot) := by
  let stride := 2 ^ Rank.shift D
  let off := frames + slot + stride * (2^g*b.val + 1)
  let target := Rank.field D frames (i.val + 2^g*b.val+1) slot
  have htarget : target < indirectBase W N g base := S.frame_bound b i slot hslot
  have hlayout := layout_bounds f w c ro Inv S
  have htargetLocal : target < localSize a := by
    have hbound : indirectBase W N g base ≤ localSize a := by
      have h := hlayout.2.1
      have hbase := hlayout.2.2.1
      have hfit := hlayout.2.2.2
      omega
    exact htarget.trans_le hbound
  have htargetEq : off + i.val * stride = target := by
    dsimp [target, off, stride, Rank.field, Rank.shift]
    ring
  have hsumEq : off + (i.val <<< Rank.shift D) = target := by
    rw [Nat.shiftLeft_eq, ← htargetEq]
  have hoff : off < 2^a := by
    have hle : off ≤ target := by rw [← hsumEq]; omega
    exact lt_of_le_of_lt hle (htargetLocal.trans_le (localSize_le_word a))
  have hfac : 1 ≤ 2^g*b.val+1 := by omega
  have hmul : stride ≤ stride * (2^g*b.val+1) := by
    calc
      stride = stride * 1 := by simp
      _ ≤ stride * (2^g*b.val+1) := Nat.mul_le_mul_left stride hfac
  have hpow : stride ≤ off := by
    dsimp [off]
    omega
  have hshiftlt : Rank.shift D < 2^a := by
    have hslt : Rank.shift D < 2 ^ Rank.shift D := Nat.lt_two_pow_self
    dsimp [stride] at hpow
    exact hslt.trans (lt_of_le_of_lt hpow hoff)
  have hshift : Gives ro s (.const (Rank.shift D)) (Rank.shift D) :=
    Gives.constant ro s hshiftlt
  have hcell := Countdown.read ro (by omega) h8
  have hterm : Gives ro s (bin .left (cell 8) (.const (Rank.shift D)))
      (i.val <<< Rank.shift D) := by
    have hbound : i.val <<< Rank.shift D < 2^a := by
      calc
        i.val <<< Rank.shift D ≤ off + (i.val <<< Rank.shift D) := Nat.le_add_left _ _
        _ = target := hsumEq
        _ < 2^a := htargetLocal.trans_le (localSize_le_word a)
    exact hcell.shl hshift hbound
  have hconst : Gives ro s
      (.const (frames + slot + 2^Rank.shift D * (2^g*b.val+1))) off := by
    apply Gives.constant
    exact hoff
  have htotal : off + (i.val <<< Rank.shift D) < 2^a := by
    rw [hsumEq]
    exact htargetLocal.trans_le (localSize_le_word a)
  have hadd := hconst.add hterm htotal
  rw [hsumEq] at hadd
  dsimp [target] at hadd
  unfold fieldExpr
  simpa [off, Rank.field, Rank.shift, Nat.shiftLeft_eq] using hadd

theorem indirectExpr_gives (f : Control.Format) (w : Wiring) (c : CodeRows D N M)
    (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (b : Fin N) (i : Fin (2^g)) (s : Data a)
    (h8 : Countdown.Value s 8 i.val) :
    Gives ro s (bin .plus (.const (indirectBase W N g base + 2^g*b.val)) (cell 8))
      (indirectBase W N g base + i.val + 2^g*b.val) := by
  have hq : i.val + 2^g*b.val < N * 2^g := by
    calc
      i.val + 2^g*b.val < 2^g + 2^g*b.val := Nat.add_lt_add_right i.isLt _
      _ = 2^g * (b.val+1) := by ring
      _ ≤ 2^g * N := Nat.mul_le_mul_left _ (by omega)
      _ = N * 2^g := Nat.mul_comm _ _
  let q : Fin (N*2^g) := ⟨i.val + 2^g*b.val, hq⟩
  have hmem := group_row_memory f w c ro Inv S q
  have hlayout := layout_bounds f w c ro Inv S
  have hbasefit : base ≤ localSize a := by omega
  have hextLe : externalBase W base ≤ base := by omega
  have hqorder : 2^g*b.val ≤ q.val := by dsimp [q]; omega
  have hbaseTerm : indirectBase W N g base + 2^g*b.val < 2^a := by
    have hbound : indirectBase W N g base + 2^g*b.val < localSize a := by
      calc
        indirectBase W N g base + 2^g*b.val ≤
            indirectBase W N g base + q.val := Nat.add_le_add_left hqorder _
        _ < externalBase W base := hmem.2.2
        _ ≤ base := hextLe
        _ ≤ localSize a := hbasefit
    exact hbound.trans_le (localSize_le_word a)
  have hcell := Countdown.read ro (by omega) h8
  have hconst := Gives.constant ro s hbaseTerm
  have htotal : indirectBase W N g base + 2^g*b.val + i.val < 2^a := by
    have hqeq : 2^g*b.val + i.val = q.val := by dsimp [q]; omega
    calc
      indirectBase W N g base + 2^g*b.val + i.val = indirectBase W N g base + q.val := by
        rw [Nat.add_assoc, hqeq]
      _ = indirectBase W N g base + i.val + 2^g*b.val := by
        dsimp [q]
        ac_rfl
      _ < 2^a := by
        calc
          indirectBase W N g base + i.val + 2^g*b.val =
              indirectBase W N g base + q.val := by
            dsimp [q]
            ac_rfl
          _ < 2^a := hmem.2.2.trans_le (hextLe.trans (hbasefit.trans (localSize_le_word a)))
  have hadd := hconst.add hcell htotal
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hadd

theorem inv_after_output_write (f : Control.Format) (w : Wiring)
    (c : CodeRows D N M) (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    {s : Data a} (hinv : Inv s) (j : Addr a) (v : Word a)
    (hj : S.frameStart ≤ j.val) : Inv (Function.update s j v) := by
  apply S.inv_stable hinv
  intro x hxlo hxhi
  have hne : x ≠ j := by
    intro he
    subst x
    omega
  exact (Function.update_of_ne hne v s).symm

def timeBound (D N M g U E : ℕ) : ℕ :=
  let Q := 2^g
  45 + M * (15 + 5*Q + Q*(U+29)) +
    N * (15 + 5*Q + Q*((D+1)*U + 11*D + 97)) + (U+72)*E

def sizeBound (D N M U : ℕ) : ℕ :=
  45 + M*(U+44) + N*((D+2)*U + 11*D + 179)

theorem run_size_eq (D N M g k base frames W a : ℕ) (c : CodeRows D N M) :
    (run D N M g k base frames W a c).size =
      35 + (List.ofFn (Fragment.size ∘ fun b : Fin M => lengthColumn (a := a) g base c b)).sum + 5 +
        (List.ofFn (Fragment.size ∘ fun b : Fin N =>
          groupColumn (a := a) D N g k base frames W c b)).sum + 5 := by
  unfold run
  change (serial [Expr.assignCode a (.const 0) (.const (M * 2^g)),
      Expr.assignCode a (.const 1) (.const base),
      Expr.assignCode a (.const 2) (.const (base + M*2^g)),
      Expr.assignCode a (.const 3) (.const (base + 2*M*2^g)),
      Expr.assignCode a (.const 11) (.const (externalBase W base)),
      Expr.assignCode a (.const 8) (.const 0),
      Expr.assignCode a (.const 9) (.const 0)]).size +
    (serial (List.ofFn fun b : Fin M => lengthColumn (a := a) g base c b)).size +
    (Expr.assignCode a (.const 8) (.const 0)).size +
    (serial (List.ofFn fun b : Fin N => groupColumn (a := a) D N g k base frames W c b)).size +
    (Expr.assignCode a (.const 8) (.const (N * 2^g))).size = _
  rw [serial_size, serial_size, serial_size]
  simp [Expr.assign_size, Expr.cost]

theorem run_size_le (D N M g k base frames W a L G : ℕ) (c : CodeRows D N M)
    (hL : (List.ofFn (Fragment.size ∘ fun b : Fin M => lengthColumn (a := a) g base c b)).sum ≤ L)
    (hG : (List.ofFn (Fragment.size ∘ fun b : Fin N =>
      groupColumn (a := a) D N g k base frames W c b)).sum ≤ G) :
    (run D N M g k base frames W a c).size ≤ 45 + L + G := by
  rw [run_size_eq]
  omega

variable {a : ℕ} {ro s t : Data a} {p x : Expr} {i n : ℕ}

/-- The value installed at an expression-computed destination. -/
theorem assigned_state (hp : Gives ro s p i) (hx : Gives ro s x n)
    (hi : i < localSize a) :
    Expr.assign ro s p x =
      Function.update s (wordOfNat (a-1) i) (wordOfNat a n) := by
  rw [Expr.assign, hp.word]
  have hv : (wordOfNat a i).val = i := word_val (hi.trans_le (localSize_le_word a))
  rw [hv, localAddr_eq hi, hx.word]

/-- The value installed at an expression-computed destination. -/
theorem assigned_target (hp : Gives ro s p i) (hx : Gives ro s x n)
    (hi : i < localSize a) :
    (Expr.assign ro s p x) (wordOfNat (a - 1) i) = wordOfNat a n := by
  rw [assigned_state hp hx hi, Function.update_self]

/-- Run a computed-address store and expose its exact output cell. -/
theorem store_runs (hp : Gives ro s p i) (hx : Gives ro s x n)
    (hi : i < localSize a)
    (hf : localSize a + Expr.assignDepth p x ≤ half a) :
    (Expr.assignCode a p x).Runs ro s (p.cost + x.cost + 3)
      (fun t => t (wordOfNat (a - 1) i) = wordOfNat a n) := by
  intro pc nxt T v inst cont
  apply Expr.assign_run p x ro (AgreeBelow.refl _ s) hf inst
  intro u hu
  apply cont
  have hi' : (wordOfNat (a - 1) i).val < localSize a := by
    rw [word_val (hi.trans_le (localSize_le a))]
    exact hi
  calc
    u (wordOfNat (a - 1) i) = (Expr.assign ro s p x) (wordOfNat (a - 1) i) :=
      (hu _ hi').symm
    _ = wordOfNat a n := assigned_target hp hx hi

/-- Fixed-size upper bound for a computed-address store. -/
theorem store_size (p x : Expr) :
    (Expr.assignCode a p x).size = p.cost + x.cost + 3 := Expr.assign_size a p x

theorem depth_le_cost (x : Expr) : x.depth ≤ x.cost := by
  induction x with
  | const n => simp [Expr.depth, Expr.cost]
  | read x ih => simp only [Expr.depth, Expr.cost]; omega
  | peek x ih => simp only [Expr.depth, Expr.cost]; omega
  | bin op x y ihx ihy => simp only [Expr.depth, Expr.cost]; omega

theorem assignDepth_le_cost (p x : Expr) :
    Expr.assignDepth p x ≤ p.cost + x.cost + 3 := by
  unfold Expr.assignDepth
  have hp := depth_le_cost p
  have hx := depth_le_cost x
  omega

theorem store_update (p x : Expr) (ro s : Data a) (i n : ℕ)
    (hp : Gives ro s p i) (hx : Gives ro s x n)
    (hi : i < localSize a)
    (hf : localSize a + Expr.assignDepth p x ≤ half a) :
    Effect (Expr.assignCode a p x) ro s (p.cost + x.cost + 3)
      (Function.update s (wordOfNat (a-1) i) (wordOfNat a n)) 1 := by
  rw [← assigned_state hp hx hi]
  exact Effect.write p x ro s hf

theorem value_update_ne {i j n : ℕ} (hi : i < localSize a) (hj : j < localSize a)
    (hne : i ≠ j) (h : Countdown.Value s i n) (v : Word a) :
    Countdown.Value (Function.update s (wordOfNat (a-1) j) v) i n := by
  have hcells : wordOfNat (a-1) i ≠ wordOfNat (a-1) j := by
    intro he
    have hv := congrArg Fin.val he
    rw [word_val (hi.trans_le (localSize_le a)), word_val (hj.trans_le (localSize_le a))] at hv
    omega
  rw [Countdown.Value, Function.update_of_ne hcells]
  exact h

/-- One finite countdown pass over a row body. The body may include frame stores
and an external-stream packer; callers supply the verified one-row transition. -/
def rows (body : Fragment a) : Fragment a := Countdown.loop 8 body

theorem rows_size (body : Fragment a) : (rows body).size = 5 + body.size :=
  Countdown.size 8 body

theorem rows_run (body : Fragment a) (n : ℕ)
    (states : ℕ → Data a) (T : ℕ)
    (hlocal : 10 ≤ localSize a) (hstack : localSize a + 2 ≤ half a)
    (hc : ∀ j : ℕ, j ≤ n → Countdown.Value (states j) 8 j)
    (hb : ∀ j : ℕ, j < n → Effect body ro (states (j + 1)) T (states j) 1) :
    Effect (rows body) ro (states n) (5 * (n + 1) + n * T) (states 0) 1 :=
  by
    simpa [rows] using Countdown.constant (ro := ro) (x := body) (i := 8) (n := n)
      (by omega) hstack states (fun _ ↦ 1) hc hb

/-- Turn a verified rank plan plus the stream-stage header into the packaged
short-record predicate consumed by the deterministic frontend. -/
theorem prepared_of_plan {H₀ H d frames : ℕ} {w : Accounting.Wiring}
    {s : Data (wordSize H)} {base : ℕ}
    (hbase : 8 ≤ base) (hbound : base ≤ Q H₀ H * 2 ^ H)
    (hplan : Rank.Plan s (format H d) (wordIndex H) base frames w)
    (hbefore : StreamStage.Before s base w (format H d)) :
    Records.Prepared H₀ H d frames w s :=
  ⟨base, hbase, hbound, hplan, hbefore⟩

end SuperlinearMcsp.WordBlock.VM.Write
