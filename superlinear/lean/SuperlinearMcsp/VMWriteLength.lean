/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWrite

/-!
# Shared-stream length table initialization

The length pass scans every shared packet and writes its encoded stream length
to the corresponding scratch cell before the row writer starts.
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment Code WordRead
open LaterScale PrimeScale VerifierSize PreparedInput IndexLanguage LayoutFit Accounting
open scoped Classical

variable {a D N M g k base frames W : ℕ}

def sharedPacketLength (f : Control.Format) (w : Wiring) (q : ℕ) : ℕ :=
  if h : q < w.shared.length then
    packetStreamLength f.positions (w.shared[q]'h)
  else 0

def lengthMemory (s : Data a) (base : ℕ) (f : Control.Format) (w : Wiring) : ℕ → Data a
  | 0 => s
  | n+1 => Function.update (lengthMemory s base f w n)
      (wordOfNat (a-1) (base+n)) (wordOfNat a (sharedPacketLength f w n))

def lengthRowsState (s : Data a) (base : ℕ) (f : Control.Format) (w : Wiring)
    (b i Q : ℕ) : Data a :=
  Expr.set (Expr.set (lengthMemory s base f w (Q*b+i)) 8 i) 9 (Q-i)

def lengthBoundary (s : Data a) (base : ℕ) (f : Control.Format) (w : Wiring)
    (Q b : ℕ) : Data a :=
  if b = 0 then s else lengthRowsState s base f w (b-1) Q Q

theorem sharedPacketLength_eq (f : Control.Format) (w : Wiring) {q : ℕ}
    (hq : q < w.shared.length) :
    sharedPacketLength f w q = packetStreamLength f.positions (w.shared[q]'hq) := by
  simp [sharedPacketLength, hq]

theorem lengthMemory_low (f : Control.Format) (w : Wiring) (s : Data a)
    (frameStart base : ℕ) (hbase : frameStart ≤ base)
    (hfit : base + w.shared.length ≤ localSize a) :
    ∀ n ≤ w.shared.length, RangeAgree 16 frameStart s (lengthMemory s base f w n) := by
  intro n
  induction n with
  | zero =>
      intro hn x hxlo hxhi
      rfl
  | succ n ih =>
      intro hn x hxlo hxhi
      have hn' : n ≤ w.shared.length := by omega
      have haddr : base+n < localSize a := by omega
      have hne : x ≠ wordOfNat (a-1) (base+n) := by
        intro he
        have hv := congrArg Fin.val he
        rw [word_val (n := base+n) (haddr.trans_le (localSize_le a))] at hv
        omega
      rw [lengthMemory, Function.update_of_ne hne]
      exact ih hn' x hxlo hxhi

theorem lengthMemory_inv (f : Control.Format) (w : Wiring) (c : CodeRows D N M)
    (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    {s : Data a} (hinv : Inv s) (hbase : S.frameStart ≤ base)
    (hfit : base + w.shared.length ≤ localSize a) :
    ∀ n ≤ w.shared.length, Inv (lengthMemory s base f w n) := by
  intro n hn
  apply S.inv_stable hinv
  exact lengthMemory_low f w s S.frameStart base hbase hfit n hn

theorem lengthMemory_reg (f : Control.Format) (w : Wiring) (s : Data a)
    (base j : ℕ) (n v : ℕ) (hreg : Countdown.Value s j v) (hbase : 16 ≤ base)
    (hfit : base+n ≤ localSize a) (hj : j < localSize a)
    (hsmall : j < 16) :
    Countdown.Value (lengthMemory s base f w n) j v := by
  induction n with
  | zero => exact hreg
  | succ n ih =>
      have haddr : base+n < localSize a := by omega
      have hne : wordOfNat (a-1) j ≠ wordOfNat (a-1) (base+n) := by
        intro he
        have hv := congrArg Fin.val he
        rw [word_val (hj.trans_le (localSize_le a)),
          word_val (haddr.trans_le (localSize_le a))] at hv
        omega
      rw [Countdown.Value, lengthMemory, Function.update_of_ne hne]
      exact ih (by omega)

theorem rangeAgree_set_reg (s : Data a) (frameStart r n : ℕ)
    (hframe : 16 ≤ frameStart) (hbound : frameStart ≤ half a) (hr : r < 16) :
    RangeAgree 16 frameStart s (Expr.set s r n) := by
  intro x hxlo hxhi
  have hne : x ≠ wordOfNat (a-1) r := by
    intro he
    have hv := congrArg Fin.val he
    rw [word_val (n := r) (by omega : r < half a)] at hv
    omega
  rw [Expr.set, Function.update_of_ne hne]

theorem lengthRowsState_inv (f : Control.Format) (w : Wiring) (c : CodeRows D N M)
    (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    {s : Data a} (hinv : Inv s) (hbase : S.frameStart ≤ base)
    (hfit : base + w.shared.length ≤ localSize a) {b i Q : ℕ}
    (hidx : Q*b+i ≤ w.shared.length) :
    Inv (lengthRowsState s base f w b i Q) := by
  have hm := lengthMemory_inv f w c ro Inv S hinv hbase hfit (Q*b+i) hidx
  apply S.inv_stable hm
  intro x hxlo hxhi
  have hframeBound : S.frameStart ≤ half a := by
    have hle : base ≤ base + w.shared.length := Nat.le_add_right _ _
    exact Nat.le_trans (Nat.le_trans hbase hle)
      (Nat.le_trans hfit (localSize_le a))
  have h8 : RangeAgree 16 S.frameStart (lengthMemory s base f w (Q*b+i))
      (Expr.set (lengthMemory s base f w (Q*b+i)) 8 i) :=
    rangeAgree_set_reg _ _ _ _ S.low hframeBound (by omega)
  have h9 : RangeAgree 16 S.frameStart
      (Expr.set (lengthMemory s base f w (Q*b+i)) 8 i)
      (Expr.set (Expr.set (lengthMemory s base f w (Q*b+i)) 8 i) 9 (Q-i)) :=
    rangeAgree_set_reg _ _ _ _ S.low hframeBound (by omega)
  exact (h8 x hxlo hxhi).trans (h9 x hxlo hxhi)

theorem lengthMemory_cell (f : Control.Format) (w : Wiring) (s : Data a)
    (base : ℕ) (hfit : base + w.shared.length ≤ localSize a)
    {q n : ℕ} (hq : q < n) (hn : n ≤ w.shared.length) :
    lengthMemory s base f w n (wordOfNat (a-1) (base+q)) =
      wordOfNat a (packetStreamLength f.positions (w.shared[q]'(by omega))) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hlast : q = n
      · subst q
        have hnlen : n < w.shared.length := by omega
        have haddr : base+n < localSize a := by omega
        rw [lengthMemory, Function.update_self, sharedPacketLength_eq f w hnlen]
      · have hq' : q < n := by omega
        have hn' : n ≤ w.shared.length := by omega
        have ih' := ih hq' hn'
        have hqaddr : base+q < localSize a := by omega
        have hnaddr : base+n < localSize a := by omega
        have hne : wordOfNat (a-1) (base+q) ≠ wordOfNat (a-1) (base+n) := by
          intro he
          have hv := congrArg Fin.val he
          rw [word_val (hqaddr.trans_le (localSize_le a)),
            word_val (hnaddr.trans_le (localSize_le a))] at hv
          omega
        rw [lengthMemory, Function.update_of_ne hne]
        exact ih'

theorem lengthRowsState_value8 (f : Control.Format) (w : Wiring) (s : Data a)
    {b i Q : ℕ} (hi : i < Q) (hQ : Q < 2^a) (hlocal : 10 ≤ localSize a) :
    Countdown.Value (lengthRowsState s base f w b i Q) 8 i := by
  unfold lengthRowsState
  have hself : Countdown.Value
      (Expr.set (lengthMemory s base f w (Q*b+i)) 8 i) 8 i := Countdown.self _ _ (by omega)
  exact Countdown.other hself (Q-i) (by omega) (by omega) (by decide)

theorem lengthRowsState_value9 (f : Control.Format) (w : Wiring) (s : Data a)
    {b i Q : ℕ} (hi : i ≤ Q) (hQ : Q < 2^a) :
    Countdown.Value (lengthRowsState s base f w b i Q) 9 (Q-i) := by
  unfold lengthRowsState
  exact Countdown.self _ _ (by omega)

theorem lengthRowsState_reg (f : Control.Format) (w : Wiring) (s : Data a)
    {b i Q j v : ℕ} (hj : j < 16) (hji : j ≠ 8) (hjj : j ≠ 9)
    (hlocal : 10 ≤ localSize a)
    (hbase : 16 ≤ base) (hfit : base+Q*b+i ≤ localSize a)
    (hreg : Countdown.Value s j v) :
    Countdown.Value (lengthRowsState s base f w b i Q) j v := by
  unfold lengthRowsState
  have hfit' : base+(Q*b+i) ≤ localSize a := by omega
  have hm := lengthMemory_reg f w s base j (Q*b+i) v hreg hbase hfit' (by omega) hj
  exact Countdown.other (Countdown.other hm i (by omega) (by omega) hji)
    (Q-i) (by omega) (by omega) hjj

theorem lengthRowsState_next (f : Control.Format) (w : Wiring) (s : Data a)
    {b i Q value : ℕ} (hbase : 16 ≤ base)
    (haddr : base + Q*b+i < localSize a)
    (hvalue : sharedPacketLength f w (Q*b+i) = value) :
    Expr.set (Expr.set
      (Function.update (lengthRowsState s base f w b i Q)
        (wordOfNat (a-1) (base+Q*b+i)) (wordOfNat a value))
      8 (i+1)) 9 (Q-i-1) = lengthRowsState s base f w b (i+1) Q := by
  let mem := lengthMemory s base f w (Q*b+i)
  let addr := wordOfNat (a-1) (base+Q*b+i)
  let r8 := wordOfNat (a-1) 8
  let r9 := wordOfNat (a-1) 9
  have h16 : 16 ≤ half a := by
    have hlocal : 16 < localSize a := by omega
    exact (le_of_lt hlocal).trans (localSize_le a)
  have haddrVal : (wordOfNat (a-1) (base+Q*b+i)).val = base+Q*b+i :=
    word_val (haddr.trans_le (localSize_le a))
  have h8Val : (wordOfNat (a-1) 8).val = 8 := word_val (by omega : 8 < half a)
  have h9Val : (wordOfNat (a-1) 9).val = 9 := word_val (by omega : 9 < half a)
  have h8addr : r8 ≠ addr := by
    intro he
    have hv := congrArg Fin.val he
    have hv' : (wordOfNat (a-1) 8).val =
        (wordOfNat (a-1) (base+Q*b+i)).val := by simpa [r8, addr] using hv
    rw [h8Val, haddrVal] at hv'
    omega
  have h9addr : r9 ≠ addr := by
    intro he
    have hv := congrArg Fin.val he
    have hv' : (wordOfNat (a-1) 9).val =
        (wordOfNat (a-1) (base+Q*b+i)).val := by simpa [r9, addr] using hv
    rw [h9Val, haddrVal] at hv'
    omega
  have h98 : r9 ≠ r8 := by
    intro he
    have hv := congrArg Fin.val he
    rw [h9Val, h8Val] at hv
    omega
  have hmove :
      Function.update (Function.update (Function.update mem r8 (wordOfNat a i))
        r9 (wordOfNat a (Q-i))) addr (wordOfNat a value) =
      Function.update (Function.update (Function.update mem addr (wordOfNat a value))
        r8 (wordOfNat a i)) r9 (wordOfNat a (Q-i)) := by
    rw [Function.update_comm h9addr (wordOfNat a (Q-i)) (wordOfNat a value)
      (Function.update mem r8 (wordOfNat a i))]
    exact congrArg (fun z => Function.update z r9 (wordOfNat a (Q-i)))
      (Function.update_comm h8addr (wordOfNat a i) (wordOfNat a value) mem)
  unfold lengthRowsState
  dsimp only [mem, addr, r8, r9, Expr.set]
  rw [hmove]
  have hnew8 : Q-(i+1) = Q-i-1 := by omega
  have hmemStep : lengthMemory s base f w (Q*b+(i+1)) =
      Function.update mem addr (wordOfNat a value) := by
    have hidx : Q*b+(i+1) = Q*b+i+1 := by omega
    rw [hidx, lengthMemory, hvalue]
    have hadd : base+(Q*b+i) = base+Q*b+i := by omega
    rw [hadd]
  rw [Function.update_comm h98 (wordOfNat a (Q-i)) (wordOfNat a (i+1))
    (Function.update (Function.update mem addr (wordOfNat a value))
      r8 (wordOfNat a i))]
  rw [Function.update_idem, Function.update_idem]
  rw [hnew8]
  rw [hmemStep]

theorem lengthRowsState_cell (f : Control.Format) (w : Wiring) (s : Data a)
    {b i Q q : ℕ} (hbase : 16 ≤ base)
    (haddr : base+q < localSize a) :
    lengthRowsState s base f w b i Q (wordOfNat (a-1) (base+q)) =
      lengthMemory s base f w (Q*b+i) (wordOfNat (a-1) (base+q)) := by
  let addr := wordOfNat (a-1) (base+q)
  have h16 : 16 ≤ half a := by
    have hlocal : 16 < localSize a := by omega
    exact (le_of_lt hlocal).trans (localSize_le a)
  have haddrVal : addr.val = base+q := word_val (haddr.trans_le (localSize_le a))
  have h8 : addr ≠ wordOfNat (a-1) 8 := by
    intro he
    have hv := congrArg Fin.val he
    rw [haddrVal, word_val (by omega : 8 < half a)] at hv
    omega
  have h9 : addr ≠ wordOfNat (a-1) 9 := by
    intro he
    have hv := congrArg Fin.val he
    rw [haddrVal, word_val (by omega : 9 < half a)] at hv
    omega
  unfold lengthRowsState Expr.set
  rw [Function.update_of_ne h9, Function.update_of_ne h8]

def lengthPass (g base : ℕ) (c : CodeRows D N M) : Fragment a :=
  (serial (List.ofFn fun b : Fin M => lengthColumn g base c b)) ;;ᵥ
    Expr.assignCode a (.const 8) (.const 0)

def lengthColumnTime (Q : ℕ) (c : CodeRows D N M) (b : Fin M) : ℕ :=
  5*(Q+1) + 10 + Q*((c.len b).cost+29)

theorem length_pass_effect (f : Control.Format) (w : Wiring) (c : CodeRows D N M)
    (ro : Data a) (Inv : Data a → Prop)
    (S : Spec D N M g k base frames W a f w c ro Inv)
    (U : ℕ) (hcost : ExprCostBound U c) (hq : 2^g < 2^a)
    (hstack : localSize a + U + 9 ≤ half a)
    {s : Data a} (hinv : Inv s) :
    Effect (lengthPass (a := a) g base c) ro s
      (5 + (List.ofFn fun b : Fin M => lengthColumnTime (2^g) c b).sum)
      (Expr.set (lengthBoundary s base f w (2^g) M) 8 0) 1 := by
  let Q := 2^g
  have hQpos : 0 < Q := by simp [Q]
  have hlayout := layout_bounds f w c ro Inv S
  have hfit : base+w.shared.length ≤ localSize a := hlayout.2.2.2
  have hbase : S.frameStart ≤ base := by
    have hprefix := S.prefix_bound
    have hfirst := hlayout.2.1
    have hsecond := hlayout.2.2.1
    omega
  have hbase16 : 16 ≤ base := S.low.trans hbase
  have hlocal : 10 ≤ localSize a := by omega
  have hstackExpr : ∀ b : Fin M,
      localSize a + Expr.assignDepth
        (bin .plus (.const (base+Q*b.val)) (cell 8)) (c.len b) ≤ half a := by
    intro b
    have hp : (bin .plus (.const (base+Q*b.val)) (cell 8)).cost = 6 := rfl
    have hdepth := assignDepth_le_cost
      (bin .plus (.const (base+Q*b.val)) (cell 8)) (c.len b)
    have hle : Expr.assignDepth
        (bin .plus (.const (base+Q*b.val)) (cell 8)) (c.len b) ≤ U+9 := by
      have hlen := hcost.len b
      calc
        _ ≤ (bin .plus (.const (base+Q*b.val)) (cell 8)).cost + (c.len b).cost + 3 := hdepth
        _ = 6 + (c.len b).cost + 3 := by rw [hp]
        _ ≤ U+9 := by omega
    exact (Nat.add_le_add_left hle (localSize a)).trans hstack
  have hmemStep (b : Fin M) (i : ℕ) (hi : i < Q) :
      Q*b.val+i < w.shared.length := by
    have hb1 : b.val+1 ≤ M := Nat.succ_le_of_lt b.isLt
    have hmul : Q*(b.val+1) ≤ Q*M := Nat.mul_le_mul_left Q hb1
    have hflat : Q*b.val+i < Q*(b.val+1) := by
      calc
        Q*b.val+i < Q*b.val+Q := Nat.add_lt_add_left hi _
        _ = Q*(b.val+1) := (Nat.mul_succ Q b.val).symm
    have hmul' : Q*(b.val+1) ≤ M*Q := by
      calc
        Q*(b.val+1) ≤ Q*M := hmul
        _ = M*Q := Nat.mul_comm _ _
    have hflat' : Q*b.val+i < M*Q := Nat.lt_of_lt_of_le hflat hmul'
    calc
      Q*b.val+i < M*Q := hflat'
      _ = w.shared.length := by simpa [Q] using S.shared.symm
  have hbody (b : Fin M) (i : ℕ) (hi : i < Q) :
      Effect (lengthBody (a := a) g base c b) ro
        (lengthRowsState s base f w b.val i Q) ((c.len b).cost+29)
        (lengthRowsState s base f w b.val (i+1) Q) 1 := by
    have hidx := hmemStep b i hi
    have haddr : base+Q*b.val+i < localSize a := by omega
    let ix : Fin Q := ⟨i, hi⟩
    let row := lengthRowsState s base f w b.val i Q
    have hrowInv : Inv row := lengthRowsState_inv f w c ro Inv S hinv hbase hfit
      (by have := hidx; omega)
    have hrow8 : Countdown.Value row 8 i :=
      lengthRowsState_value8 f w s hi hq hlocal
    have hrow9 : Countdown.Value row 9 (Q-i) :=
      lengthRowsState_value9 f w s (by omega) hq
    let val := packetStreamLength f.positions (w.shared[i+Q*b.val]'(by
      simpa [ix, Q] using S.shared_q_bound b ix))
    have hval : Gives ro row (c.len b) val := by
      exact S.len_value b ix row hrowInv (by simpa [row] using hrow8)
    have hsharedVal : sharedPacketLength f w (Q*b.val+i) = val := by
      calc
        sharedPacketLength f w (Q*b.val+i) =
            packetStreamLength f.positions (w.shared[Q*b.val+i]'hidx) :=
          sharedPacketLength_eq f w hidx
        _ = val := by
          let idx₂ : Fin w.shared.length :=
            ⟨i+2^g*b.val, by simpa [Q] using S.shared_q_bound b ix⟩
          have hfin : (⟨Q*b.val+i,hidx⟩ : Fin w.shared.length) = idx₂ := by
            apply Fin.ext
            change Q*b.val+i = i+2^g*b.val
            dsimp [Q]
            omega
          exact congrArg (fun z : Fin w.shared.length =>
            packetStreamLength f.positions w.shared[z]) hfin
    have hconst : Gives ro row (.const (base+Q*b.val)) (base+Q*b.val) :=
      Gives.constant ro row (by
        calc
          base+Q*b.val ≤ base+Q*b.val+i := by omega
          _ < localSize a := haddr
          _ ≤ 2^a := localSize_le_word a)
    have hcell := Countdown.read ro (by omega) hrow8
    have hp : Gives ro row (bin .plus (.const (base+Q*b.val)) (cell 8))
        (base+Q*b.val+i) := hconst.add hcell (haddr.trans_le (localSize_le_word a))
    have hassigned := assigned_state hp hval haddr
    have hrem : Q-i = (Q-i-1)+1 := by omega
    have hnext := lengthRowsState_next f w s (b := b.val) (i := i) (Q := Q)
      (value := val) hbase16 haddr hsharedVal
    have he := lengthBody_effect (a := a) (g := g) (base := base) c b ro row i
      (Q-i-1) val hlocal S.base_low hrow8 (hrem ▸ hrow9) hval
      (by omega) haddr (hstackExpr b) (by omega)
    rw [hassigned] at he
    rw [hnext] at he
    have hpCost : (bin .plus (.const (base+Q*b.val)) (cell 8)).cost = 6 := rfl
    have htime : (bin .plus (.const (base+Q*b.val)) (cell 8)).cost + (c.len b).cost + 23 =
        (c.len b).cost+29 := by rw [hpCost]; omega
    have he' : Effect (lengthBody (a := a) g base c b) ro row
        ((c.len b).cost+29) (lengthRowsState s base f w b.val (i+1) Q) 1 := by
      rw [← htime]
      exact he
    simpa [row] using he'

  let states : ℕ → Data a := lengthBoundary s base f w Q
  let code : List (Fragment a) := List.ofFn fun b : Fin M => lengthColumn g base c b
  let times : List ℕ := List.ofFn fun b : Fin M => lengthColumnTime Q c b
  have hcodeLen : code.length = M := by simp [code]
  have hcol (j : ℕ) (hj : j < M) :
      Effect (lengthColumn (a := a) g base c ⟨j,hj⟩) ro (states j)
        (lengthColumnTime Q c ⟨j,hj⟩) (states (j+1)) 1 := by
    let b : Fin M := ⟨j,hj⟩
    have hinit : Expr.set (Expr.set (states j) 8 0) 9 Q =
        lengthRowsState s base f w j 0 Q := by
      by_cases hj0 : j = 0
      · subst j
        simp [states, lengthBoundary, lengthRowsState, lengthMemory]
      · have hjpos : 1 ≤ j := by omega
        have hidx : Q*(j-1)+Q = Q*j := by
          calc
            Q*(j-1)+Q = Q*((j-1)+1) := (Nat.mul_succ Q (j-1)).symm
            _ = Q*j := by rw [Nat.sub_add_cancel hjpos]
        have h89 : wordOfNat (a-1) 9 ≠ wordOfNat (a-1) 8 := by
          intro heq
          have hv := congrArg Fin.val heq
          rw [word_val (by omega : 9 < half a), word_val (by omega : 8 < half a)] at hv
          omega
        simp only [states, lengthBoundary, ite_eq_right hj0, lengthRowsState, hidx,
          Nat.sub_self, Nat.sub_zero, Nat.add_zero, Expr.set]
        rw [Function.update_comm h89 (wordOfNat a 0) (wordOfNat a 0)
          (Function.update (lengthMemory s base f w (Q*j)) (wordOfNat (a-1) 8)
            (wordOfNat a Q))]
        simp only [Function.update_idem]
    have hb (i : ℕ) (hi : i < Q) :
        Effect (lengthBody (a := a) g base c b) ro
          (lengthRowsState s base f w j i Q) ((c.len b).cost+29)
          (lengthRowsState s base f w j (i+1) Q) 1 := by
      simpa [b] using hbody b i hi
    have hc (i : ℕ) (hi : i ≤ Q) : Countdown.Value
        (lengthRowsState s base f w j i Q) 9 (Q-i) :=
      lengthRowsState_value9 f w s hi hq
    have he := lengthColumn_effect (a := a) (g := g) (base := base) c b ro
      (states j) (fun i => lengthRowsState s base f w j i Q) ((c.len b).cost+29)
      hlocal (by omega) hq hinit hc hb
    have hend : lengthRowsState s base f w j Q Q = states (j+1) := by
      simp [states, lengthBoundary]
    rw [hend] at he
    simpa [b, lengthColumnTime] using he
  have hreset : Effect (Expr.assignCode a (.const 8) (.const 0)) ro (states M) 5
      (Expr.set (states M) 8 0) 1 := by
    exact Expr.write (by omega) (Gives.constant ro (states M) (Nat.two_pow_pos a))
      (by simpa [Expr.assignDepth, Expr.depth] using (show localSize a+3≤half a by omega))
  have htail : Effect (Expr.assignCode a (.const 8) (.const 0)) ro
      (states code.length) 5 (Expr.set (states M) 8 0) 1 := by
    simpa [hcodeLen] using hreset
  have hserial := serial_prefix_effect times code
      (Expr.assignCode a (.const 8) (.const 0)) ro s
      (Expr.set (states M) 8 0) states 5 (by simp [states, lengthBoundary])
      (by simp [code, times])
      (by
        intro i hi
        have hiM : i < M := by simpa [code] using hi
        simpa [code, times] using hcol i hiM)
      htail
  have hpass : Effect (lengthPass (a := a) g base c) ro s
      (5 + (List.ofFn fun b : Fin M => lengthColumnTime (2^g) c b).sum)
      (Expr.set (states M) 8 0) 1 := by
    simpa [lengthPass, code, times, Nat.add_comm] using hserial
  exact hpass

end SuperlinearMcsp.WordBlock.VM.Write
