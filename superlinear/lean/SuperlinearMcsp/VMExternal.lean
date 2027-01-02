/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMSlices
import SuperlinearMcsp.VMCounter

/-!
# Packing a bit stream into consecutive RAM words
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.External

open Expr ProgramISA Fragment Slices WordRead Packet SharedStreams
open scoped Classical

variable {a k : ℕ} {ro s t : Data a} {bs : Bits}

/-- The source expression is evaluated with the current stream index in cell 15. -/
def index : Expr := cell 15

def address (k : ℕ) (p : Expr) :=
  bin .plus p (bin .right index (.const k))

def offset (a : ℕ) := bin .mask index (.const (a - 1))

def prefixMask (a : ℕ) := Expr.dec a (bin .left (.const 1) (offset a))

def writeExpr (a k pReg : ℕ) (bit : Expr) :=
  let ptr := address k (cell pReg)
  let off := offset a
  let mask := prefixMask a
  let shifted := bin .left bit off
  let old := read ptr
  bin .join (bin .mask old mask) shifted

def writeBit (a k pReg : ℕ) (bit : Expr) :=
  Expr.assignCode a (address k (cell pReg)) (writeExpr a k pReg bit)

private def incrementIndex :=
  Expr.assignCode a (.const 15) (bin .plus (cell 15) (.const 1))

private def initRemaining (lenReg : ℕ) := Expr.assignCode a (.const 12) (cell lenReg)
private def initIndex := Expr.assignCode a (.const 15) (.const 0)

private def bitBody (a k pReg : ℕ) (bit : Expr) :=
  writeBit a k pReg bit ;;ᵥ incrementIndex ;;ᵥ Countdown.decrement a 12

/-- The generated fragment has size independent of the bit-stream length. -/
def pack (k pReg lenReg : ℕ) (bit : Expr) : Fragment a :=
  initRemaining lenReg ;;ᵥ initIndex ;;ᵥ Fragment.loop (Expr.user a (cell 12)) (Expr.first a)
    (bitBody a k pReg bit)

theorem pack_size (k pReg lenReg : ℕ) (bit : Expr) :
    (pack (a := a) k pReg lenReg bit).size = bit.cost + 85 := by
  simp [pack, Fragment.seq, Fragment.loop, initRemaining, initIndex,
    Expr.assign_size, Expr.user_size, bitBody, writeBit, writeExpr, address, offset, prefixMask,
    Expr.cost, Expr.dec, Expr.cell, index, incrementIndex, Countdown.decrement]
  omega

/-- The first `i` bits already installed in word `w`. -/
def prefixWord (k : ℕ) (bs : Bits) (i w : ℕ) : ℕ :=
  encode ((bs.drop (w * wordWidth k)).take
    (min (wordWidth k) (i - w * wordWidth k)))

def PackedPrefix (s : Data a) (k p : ℕ) (bs : Bits) (i : ℕ) : Prop :=
  ∀ w, w < Timeout.blocks k i →
    s (wordOfNat (a-1) (p+w)) = wordOfNat a (prefixWord k bs i w)

/-- Agreement on the read-only interval that precedes the destination buffer. -/
def RangeAgree (lo hi : ℕ) (s t : Data a) : Prop :=
  ∀ j : Addr a, lo ≤ j.val → j.val < hi → s j = t j

theorem RangeAgree.refl (lo hi : ℕ) (s : Data a) : RangeAgree lo hi s s :=
  fun _ _ _ ↦ rfl

theorem RangeAgree.trans {lo hi : ℕ} {s t u : Data a}
    (h : RangeAgree lo hi s t) (h' : RangeAgree lo hi t u) :
    RangeAgree lo hi s u := fun j hjlo hjhi ↦ (h j hjlo hjhi).trans (h' j hjlo hjhi)

def stepState (k p n i : ℕ) (bs : Bits) (s : Data a) : Data a :=
  Expr.set
    (Expr.set
      (Function.update s (wordOfNat (a-1) (p+i/a))
        (wordOfNat a (prefixWord k bs (i+1) (i/a))))
      15 (i+1))
    12 (n-(i+1))

def afterBits (k p n : ℕ) (bs : Bits) (s : Data a) : ℕ → Data a
  | 0 => s
  | i+1 => stepState k p n i bs (afterBits k p n bs s i)

def PackOutput (frameStart row p k : ℕ) (bs : Bits)
    (Inv : Data a → Prop) (s t : Data a) : Prop :=
  Inv t ∧ Countdown.Value t 8 row ∧ Countdown.Value t 13 p ∧
    Countdown.Value t 14 bs.length ∧ Countdown.Value t 12 0 ∧
    Countdown.Value t 15 bs.length ∧ Slices.Tape t k p bs ∧
    (∀ j : Addr a, j.val < localSize a →
      j ≠ wordOfNat (a-1) 12 → j ≠ wordOfNat (a-1) 15 →
      (j.val < p ∨ p + Timeout.blocks k bs.length ≤ j.val) → t j = s j) ∧
    RangeAgree 16 frameStart s t

theorem RangeAgree.update {lo hi : ℕ} (h : RangeAgree lo hi s t) {j : Addr a}
    (hj : j.val < lo ∨ hi ≤ j.val) (v : Word a) :
    RangeAgree lo hi s (Function.update t j v) := by
  intro x hxlo hxhi
  have hne : x ≠ j := by
    intro he
    subst x
    omega
  rw [Function.update_of_ne hne, h x hxlo hxhi]

private theorem blocks_mono {m n : ℕ} (h : m ≤ n) :
    Timeout.blocks k m ≤ Timeout.blocks k n := by
  unfold Timeout.blocks
  exact Nat.div_le_div_right (Nat.add_le_add_right h _)

private theorem index_lt_blocks {i n : ℕ} (hk : wordWidth k = a) (hi : i < n) :
    i/a < Timeout.blocks k n := by
  by_contra hb
  have hle : Timeout.blocks k n ≤ i/a := Nat.le_of_not_gt hb
  have hm : Timeout.blocks k n*a ≤ (i/a)*a := Nat.mul_le_mul_right a hle
  have hc := Timeout.blocks_cover k n
  have hc' : n ≤ Timeout.blocks k n*a := by simpa [hk] using hc
  have hd : (i/a)*a+i%a=i := by simpa only [Nat.mul_comm (a) (i/a)] using
    (Nat.div_add_mod i a)
  omega

theorem afterBits_outside (k p n : ℕ) (bs : Bits)
    (hk : wordWidth k = a) (hfit : p + Timeout.blocks k n ≤ localSize a)
    (s : Data a) (i : ℕ) (hi : i ≤ n) :
    ∀ j : Addr a, j.val < localSize a →
      j ≠ wordOfNat (a-1) 12 → j ≠ wordOfNat (a-1) 15 →
      (j.val < p ∨ p + Timeout.blocks k n ≤ j.val) →
      afterBits k p n bs s i j = s j := by
  induction i with
  | zero =>
      intro j hj h12 h15 hout
      rfl
  | succ i ih =>
      have hilen : i < n := by omega
      have hq : i/a < Timeout.blocks k n := index_lt_blocks hk hilen
      have haddr : p+i/a < localSize a := by omega
      have haddrVal : (wordOfNat (a-1) (p+i/a)).val = p+i/a :=
        word_val (haddr.trans_le (localSize_le a))
      have hne : ∀ j : Addr a,
          (j.val < p ∨ p + Timeout.blocks k n ≤ j.val) →
          j ≠ wordOfNat (a-1) (p+i/a) := by
        intro j hout he
        have hv := congrArg Fin.val he
        rw [haddrVal] at hv
        have hsum : p ≤ p+i/a := Nat.le_add_right p (i/a)
        have hsum' : p+i/a < p+Timeout.blocks k n := Nat.add_lt_add_left hq p
        rcases hout with hbelow | habove
        · rw [hv] at hbelow
          exact (Nat.not_lt_of_ge hsum hbelow).elim
        · rw [hv] at habove
          exact (Nat.not_le_of_gt hsum' habove).elim
      intro j hj h12 h15 hout
      change (Expr.set (Expr.set
        (Function.update (afterBits k p n bs s i)
          (wordOfNat (a-1) (p+i/a))
          (wordOfNat a (prefixWord k bs (i+1) (i/a))))
        15 (i+1)) 12 (n-(i+1))) j = s j
      rw [Expr.set, Function.update_of_ne h12,
        Expr.set, Function.update_of_ne h15,
        Function.update_of_ne (hne j hout)]
      exact ih (by omega) j hj h12 h15 hout

private theorem cell_ne {i j : ℕ} (hi : i < localSize a) (hj : j < localSize a)
    (hne : i ≠ j) : wordOfNat (a-1) i ≠ wordOfNat (a-1) j := by
  intro he
  have hv := congrArg Fin.val he
  rw [word_val (hi.trans_le (localSize_le a)), word_val (hj.trans_le (localSize_le a))] at hv
  omega

private theorem value_update_ne {i j n : ℕ} (hi : i < localSize a) (hj : j < localSize a)
    (hne : i ≠ j) (h : Countdown.Value s i n) (v : Word a) :
    Countdown.Value (Function.update s (wordOfNat (a-1) j) v) i n := by
  rw [Countdown.Value, Function.update_of_ne (cell_ne hi hj hne)]
  exact h

theorem PackedPrefix.updateCell {p i : ℕ} {v : Word a}
    (h : PackedPrefix s k p bs i) (r : ℕ)
    (hrp : r < p)
    (hfit : p + Timeout.blocks k i ≤ localSize a) :
    PackedPrefix (Function.update s (wordOfNat (a-1) r) v) k p bs i := by
  intro w hw
  have haddr : p+w < localSize a := by omega
  have hr : r < localSize a := by omega
  have hne : wordOfNat (a-1) (p+w) ≠ wordOfNat (a-1) r := by
    intro he
    have hv := congrArg Fin.val he
    rw [word_val (haddr.trans_le (localSize_le a)),
      word_val (hr.trans_le (localSize_le a))] at hv
    omega
  rw [Function.update_of_ne hne, h w hw]

theorem prefixWord_step_current (i : ℕ) (hk : wordWidth k = a) (hi : i < bs.length) :
    prefixWord k bs (i+1) (i/a) =
      (prefixWord k bs i (i/a) &&& wordMask (i%a)) |||
        (bs[i]'hi).toNat <<< (i%a) := by
  have ha : 0 < a := by rw [← hk]; exact Nat.two_pow_pos k
  have hr := Nat.mod_lt i ha
  have hd : a * (i / a) + i % a = i := Nat.div_add_mod i a
  have hd' : (i / a) * a + i % a = i := by nlinarith [hd]
  have hbase : i / a * a ≤ i := by omega
  have hdiff : i - i / a * a = i % a := by omega
  have hdiff' : i + 1 - i / a * a = i % a + 1 := by omega
  have hm : min (wordWidth k) (i - i / a * wordWidth k) = i % a := by
    rw [hk, hdiff, Nat.min_eq_right hr.le]
  have hm' : min (wordWidth k) (i + 1 - i / a * wordWidth k) = i % a + 1 := by
    rw [hk, hdiff', Nat.min_eq_right (by omega)]
  have hdrop : i % a < (bs.drop (i / a * a)).length := by
    rw [List.length_drop]
    rw [Nat.lt_sub_iff_add_lt]
    omega
  have hchunk : (bs.drop (i / a * a)).take (i % a + 1) =
      (bs.drop (i / a * a)).take (i % a) ++ [bs[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hdrop]
    simp only [Option.toList_some]
    congr 1
    rw [List.getElem_drop]
    simp only [hd']
  unfold prefixWord
  rw [hm, hm', hk, hchunk, Packet.encode_append]
  have hlen : ((bs.drop (i / a * a)).take (i % a)).length = i % a := by
    rw [List.length_take, List.length_drop]
    omega
  simp only [hlen]
  have hs := Packet.encode_lt ((bs.drop (i / a * a)).take (i % a))
  have hs' : encode ((bs.drop (i / a * a)).take (i % a)) < 2 ^ (i % a) := by
    calc
      encode ((bs.drop (i / a * a)).take (i % a)) <
          2 ^ ((bs.drop (i / a * a)).take (i % a)).length := hs
      _ = 2 ^ (i % a) := by rw [hlen]
  have hmask : encode ((bs.drop (i / a * a)).take (i % a)) &&&
      wordMask (i % a) = encode ((bs.drop (i / a * a)).take (i % a)) := by
    rw [wordMask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hs']
  have hcomm (x y : ℕ) : x ||| y = y ||| x := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [Bool.or_comm]
  have hsingle : encode [bs[i]'hi] = (bs[i]'hi).toNat := by simp [encode]
  rw [hsingle, hcomm, hmask]

theorem prefixWord_stable_before (i w : ℕ) (hk : wordWidth k = a)
    (hwi : w < i / a) : prefixWord k bs (i+1) w = prefixWord k bs i w := by
  have ha : 0 < a := by rw [← hk]; exact Nat.two_pow_pos k
  have hd : a * (i / a) + i % a = i := Nat.div_add_mod i a
  have hr := Nat.mod_lt i ha
  have hmul : (w+1)*a ≤ (i/a)*a := Nat.mul_le_mul_right a (Nat.succ_le_of_lt hwi)
  have hd' : (i/a)*a + i%a = i := by nlinarith [hd]
  have hdivle : (i/a)*a ≤ i := by omega
  have hmul' : w*a + a ≤ (i/a)*a := by
    calc
      w*a+a = (w+1)*a := by rw [Nat.add_mul]; simp
      _ ≤ (i/a)*a := hmul
  have hw : w * a + a ≤ i := by omega
  unfold prefixWord
  have h1 : min a (i - w * a) = a := Nat.min_eq_left (by omega)
  have h2 : min a (i + 1 - w * a) = a := Nat.min_eq_left (by omega)
  rw [← hk] at h1 h2
  rw [h1, h2]

theorem blocks_succ (i : ℕ) (hk : wordWidth k = a) :
    Timeout.blocks k (i+1) = i/a+1 := by
  have ha : 0 < a := by rw [← hk]; exact Nat.two_pow_pos k
  have hr := Nat.mod_lt i ha
  have hd := Nat.div_add_mod i a
  have hnum : i + 1 + (a - 1) = a * (i/a + 1) + i%a := by
    have hpos : 1 ≤ a := ha
    have hsum : 1 + (a - 1) = a := by omega
    calc
      i + 1 + (a - 1) = i + (1 + (a - 1)) := by omega
      _ = i + a := by rw [hsum]
      _ = a * (i/a + 1) + i%a := by nlinarith [hd]
  unfold Timeout.blocks
  rw [hk, hnum, Nat.mul_add_div ha]
  simp [Nat.div_eq_of_lt hr]

private theorem take_min_length {α : Type} (xs : List α) (n : ℕ) :
    xs.take (min n xs.length) = xs.take n := by
  by_cases h : n ≤ xs.length
  · simp [Nat.min_eq_left h]
  · have h' : xs.length ≤ n := by omega
    simp [Nat.min_eq_right h', List.take_of_length_le h']

theorem prefixWord_final (w n : ℕ) (hn : n = bs.length) :
    prefixWord k bs n w = wordBitsAt k bs w := by
  unfold prefixWord SharedStreams.wordBitsAt
  rw [hn, ← List.length_drop]
  exact congrArg encode (take_min_length (bs.drop (w * wordWidth k)) (wordWidth k))

theorem PackedPrefix.write (p i : ℕ) (hk : wordWidth k = a)
    (hfit : p + Timeout.blocks k bs.length ≤ localSize a)
    (hi : i < bs.length) (hpre : PackedPrefix s k p bs i) :
    PackedPrefix
      (Function.update s (wordOfNat (a-1) (p+i/a))
        (wordOfNat a (prefixWord k bs (i+1) (i/a))) ) k p bs (i+1) := by
  have ha : 0 < a := by rw [← hk]; exact Nat.two_pow_pos k
  have hr := Nat.mod_lt i ha
  have hd : a*(i/a)+i%a=i := Nat.div_add_mod i a
  have hd' : (i/a)*a+i%a=i := by simpa only [Nat.mul_comm (a) (i/a)] using hd
  have hqmul : (i/a)*a ≤ i := by omega
  have hqbound : i/a < Timeout.blocks k bs.length := by
    by_contra hq
    have hle : Timeout.blocks k bs.length ≤ i/a := Nat.le_of_not_gt hq
    have hm : Timeout.blocks k bs.length*a ≤ (i/a)*a := Nat.mul_le_mul_right a hle
    have hc := Timeout.blocks_cover k bs.length
    nlinarith [hi, hm, hc, hqmul]
  have haddr : p+i/a < localSize a := by omega
  have haddr_lt : p+i/a < 2^(a-1) := by
    exact haddr.trans_le (localSize_le a)
  have haddrval : (wordOfNat (a-1) (p+i/a)).val = p+i/a := word_val haddr_lt
  have hblocks := blocks_succ i hk
  intro w hw
  rw [hblocks] at hw
  have hwle : w ≤ i/a := by omega
  by_cases hweq : w = i/a
  · subst w
    rw [Function.update_self]
  · have hwl : w < i/a := by omega
    have hqle : i/a ≤ Timeout.blocks k i := by
      by_contra hq
      have hq' : Timeout.blocks k i + 1 ≤ i/a := Nat.succ_le_of_lt (Nat.lt_of_not_ge hq)
      have hm : (Timeout.blocks k i + 1)*a ≤ (i/a)*a := Nat.mul_le_mul_right a hq'
      have hc := Timeout.blocks_cover k i
      nlinarith [hm, hc, hqmul]
    have hold := hpre w (Nat.lt_of_lt_of_le hwl hqle)
    have hother : wordOfNat (a-1) (p+w) ≠ wordOfNat (a-1) (p+i/a) := by
      intro he
      have hv := congrArg Fin.val he
      have hwaddr : p+w < localSize a := by
        have hw' : w < Timeout.blocks k bs.length := Nat.lt_trans hwl hqbound
        omega
      have hwaddr_lt : p+w < 2^(a-1) := hwaddr.trans_le (localSize_le a)
      rw [word_val hwaddr_lt, haddrval] at hv
      omega
    have hstable := prefixWord_stable_before (bs := bs) i w hk hwl
    rw [Function.update_of_ne hother, hold, hstable]

theorem afterBits_invariant (k p row frameStart : ℕ) (bs : Bits)
    (Inv : Data a → Prop)
    (stable : ∀ ⦃u v⦄, Inv u → RangeAgree 16 frameStart u v → Inv v)
    (hk : wordWidth k = a) (hfit : p + Timeout.blocks k bs.length ≤ localSize a)
    (hframe : 16 ≤ frameStart) (hpframe : frameStart ≤ p)
    (hreg : 15 < localSize a)
    (hInv : Inv s) (h8 : Countdown.Value s 8 row)
    (h13 : Countdown.Value s 13 p) (h14 : Countdown.Value s 14 bs.length)
    (h12 : Countdown.Value s 12 bs.length) (h15 : Countdown.Value s 15 0)
    (i : ℕ) (hi : i ≤ bs.length) :
    Inv (afterBits k p bs.length bs s i) ∧
      Countdown.Value (afterBits k p bs.length bs s i) 8 row ∧
      Countdown.Value (afterBits k p bs.length bs s i) 13 p ∧
      Countdown.Value (afterBits k p bs.length bs s i) 14 bs.length ∧
      Countdown.Value (afterBits k p bs.length bs s i) 12 (bs.length-i) ∧
      Countdown.Value (afterBits k p bs.length bs s i) 15 i ∧
      PackedPrefix (afterBits k p bs.length bs s i) k p bs i ∧
      RangeAgree 16 frameStart s (afterBits k p bs.length bs s i) := by
  induction i with
  | zero =>
      have hpre : PackedPrefix s k p bs 0 := by
        have hblocks0 : Timeout.blocks k 0 = 0 := by
          unfold Timeout.blocks
          have ha : 0 < wordWidth k := by exact Nat.two_pow_pos k
          have hh : wordWidth k - 1 < wordWidth k := by omega
          simpa only [Nat.zero_add] using Nat.div_eq_of_lt hh
        intro w hw
        rw [hblocks0] at hw
        omega
      refine ⟨hInv, h8, h13, h14, ?_, ?_, hpre, ?_⟩
      · simpa [afterBits] using h12
      · simpa [afterBits] using h15
      · simpa [afterBits] using RangeAgree.refl 16 frameStart s
  | succ i ih =>
      have hiprev : i ≤ bs.length := by omega
      have hprev := ih hiprev
      rcases hprev with ⟨hInvPrev, h8Prev, h13Prev, h14Prev,
        h12Prev, h15Prev, hprePrev, hRAprev⟩
      have hilen : i < bs.length := by omega
      have hq : i/a < Timeout.blocks k bs.length := index_lt_blocks hk hilen
      have haddr : p+i/a < localSize a := by omega
      have haddrVal : (wordOfNat (a-1) (p+i/a)).val = p+i/a :=
        word_val (haddr.trans_le (localSize_le a))
      have h8local : 8 < localSize a := by omega
      have h12local : 12 < localSize a := by omega
      have h13local : 13 < localSize a := by omega
      have h14local : 14 < localSize a := by omega
      have h15local : 15 < localSize a := by omega
      let v1 := Function.update (afterBits k p bs.length bs s i)
        (wordOfNat (a-1) (p+i/a))
        (wordOfNat a (prefixWord k bs (i+1) (i/a)))
      let v2 := Expr.set v1 15 (i+1)
      let v3 := Expr.set v2 12 (bs.length-(i+1))
      have hfitNext : p + Timeout.blocks k (i+1) ≤ localSize a := by
        exact (Nat.add_le_add_left (blocks_mono (Nat.succ_le_of_lt hilen)) p).trans hfit
      have hdestge : 16 ≤ p+i/a := by
        exact hframe.trans (hpframe.trans (Nat.le_add_right p (i/a)))
      have hpre1 : PackedPrefix v1 k p bs (i+1) :=
        PackedPrefix.write (s := afterBits k p bs.length bs s i) p i hk hfit hilen hprePrev
      have hpre2 : PackedPrefix v2 k p bs (i+1) := by
        simpa [v2, Expr.set] using
          hpre1.updateCell (r := 15) (hrp := by omega) hfitNext
            (v := wordOfNat a (i+1))
      have hpre3 : PackedPrefix v3 k p bs (i+1) := by
        simpa [v3, Expr.set] using
          hpre2.updateCell (r := 12) (hrp := by omega) hfitNext
            (v := wordOfNat a (bs.length-(i+1)))
      have hRA1 : RangeAgree 16 frameStart
          (afterBits k p bs.length bs s i) v1 := by
        simpa [v1] using RangeAgree.update
          (RangeAgree.refl 16 frameStart (afterBits k p bs.length bs s i))
          (j := wordOfNat (a-1) (p+i/a)) (Or.inr (by rw [haddrVal]; exact hpframe.trans (Nat.le_add_right p (i/a))))
          (wordOfNat a (prefixWord k bs (i+1) (i/a)))
      have hRA2 : RangeAgree 16 frameStart v1 v2 := by
        simpa [v2, Expr.set] using RangeAgree.update
          (RangeAgree.refl 16 frameStart v1)
          (j := wordOfNat (a-1) 15) (Or.inl (by
            rw [word_val (h15local.trans_le (localSize_le a))]
            omega)) (wordOfNat a (i+1))
      have hRA3 : RangeAgree 16 frameStart v2 v3 := by
        simpa [v3, Expr.set] using RangeAgree.update
          (RangeAgree.refl 16 frameStart v2)
          (j := wordOfNat (a-1) 12) (Or.inl (by
            rw [word_val (h12local.trans_le (localSize_le a))]
            omega)) (wordOfNat a (bs.length-(i+1)))
      have hRA : RangeAgree 16 frameStart
          (afterBits k p bs.length bs s i) v3 := hRA1.trans (hRA2.trans hRA3)
      have hInvNext : Inv v3 := stable hInv (hRAprev.trans hRA)
      have hne8 : 8 ≠ p+i/a := by omega
      have hne13 : 13 ≠ p+i/a := by omega
      have hne14 : 14 ≠ p+i/a := by omega
      have h8_1 : Countdown.Value v1 8 row :=
        value_update_ne h8local haddr hne8 h8Prev _
      have h8_2 : Countdown.Value v2 8 row :=
        value_update_ne h8local h15local (by omega) h8_1 _
      have h8_3 : Countdown.Value v3 8 row :=
        value_update_ne h8local h12local (by omega) h8_2 _
      have h13_1 : Countdown.Value v1 13 p :=
        value_update_ne h13local haddr hne13 h13Prev _
      have h13_2 : Countdown.Value v2 13 p :=
        value_update_ne h13local h15local (by omega) h13_1 _
      have h13_3 : Countdown.Value v3 13 p :=
        value_update_ne h13local h12local (by omega) h13_2 _
      have h14_1 : Countdown.Value v1 14 bs.length :=
        value_update_ne h14local haddr hne14 h14Prev _
      have h14_2 : Countdown.Value v2 14 bs.length :=
        value_update_ne h14local h15local (by omega) h14_1 _
      have h14_3 : Countdown.Value v3 14 bs.length :=
        value_update_ne h14local h12local (by omega) h14_2 _
      have hlenLt : bs.length < 2^a := by
        have hv := (v2 (wordOfNat (a-1) 14)).isLt
        have heq : (v2 (wordOfNat (a-1) 14)).val = bs.length := h14_2
        omega
      have h15_2 : Countdown.Value v2 15 (i+1) :=
        Countdown.self v1 15 (by omega)
      have h15_3 : Countdown.Value v3 15 (i+1) :=
        Countdown.other h15_2 (bs.length-(i+1)) h15local h12local (by decide)
      have h12_3 : Countdown.Value v3 12 (bs.length-(i+1)) :=
        Countdown.self v2 12 (by omega)
      simpa [afterBits, stepState, v1, v2, v3, Expr.set] using
        ⟨hInvNext, h8_3, h13_3, h14_3, h12_3, h15_3, hpre3, hRAprev.trans hRA⟩

theorem writeExpr_gives (k pReg p i : ℕ) (bit : Expr)
    (hk : wordWidth k = a) (hpReg : pReg < localSize a) (hiReg : 15 < localSize a)
    (hfit : p + Timeout.blocks k bs.length ≤ localSize a)
    (hi : i < bs.length) (hp : Countdown.Value s pReg p)
    (hidx : Countdown.Value s 15 i) (hprefix : PackedPrefix s k p bs i)
    (hbit : Gives ro s bit (bs[i]'hi).toNat) :
    Gives ro s (writeExpr a k pReg bit) (prefixWord k bs (i+1) (i/a)) := by
  have ha : 0 < a := by rw [← hk]; exact Nat.two_pow_pos k
  have hmod : i % a < a := Nat.mod_lt i ha
  have hdivlt : i/a < Timeout.blocks k bs.length := by
    by_contra hb
    have hle : Timeout.blocks k bs.length ≤ i/a := Nat.le_of_not_gt hb
    have hmul : Timeout.blocks k bs.length * a ≤ (i/a)*a := Nat.mul_le_mul_right a hle
    have hc := Timeout.blocks_cover k bs.length
    have hc' : bs.length ≤ Timeout.blocks k bs.length*a := by simpa [hk] using hc
    have hd : (i/a)*a+i%a=i := by simpa only [Nat.mul_comm (a) (i/a)] using
      (Nat.div_add_mod i a)
    omega
  have hptr : Gives ro s (address k (cell pReg)) (p+i/a) := by
    have hbase := Countdown.read ro hpReg hp
    have hidxG := Countdown.read ro hiReg hidx
    have hklt : k < 2^a := by
      have hka : k < wordWidth k := by simpa [wordWidth] using Nat.lt_two_pow_self
      rw [hk] at hka
      exact hka.trans Nat.lt_two_pow_self
    have hconst := Gives.constant ro s hklt
    have hshift := hidxG.shr hconst
    have hdiv : Gives ro s (bin .right index (.const k)) (i/a) := by
      have heq : i / 2^k = i/a := by rw [← hk, wordWidth]
      have hshift' : Gives ro s (bin .right (cell 15) (.const k)) (i/2^k) := by
        simpa [cell, Nat.shiftRight_eq_div_pow] using hshift
      simpa [index, heq] using hshift'
    have hbound : p+i/a < 2^a := by
      have : p+i/a < localSize a := by omega
      exact this.trans_le (localSize_le_word a)
    simpa [address] using hbase.add hdiv hbound
  have hidxG := Countdown.read ro hiReg hidx
  have hoff : Gives ro s (offset a) (i%a) := by
    have hc : Gives ro s (.const (a-1)) (a-1) :=
      Gives.constant ro s (by have hh : a < 2^a := Nat.lt_two_pow_self; omega)
    have hg := hidxG.mask hc
    have heq : i &&& (a-1) = i%a := by
      rw [← hk]
      exact Nat.and_two_pow_sub_one_eq_mod i k
    change Gives ro s (offset a) (i%a)
    simpa [offset, index, heq] using hg
  have hpow : 2^(i%a) < 2^a := Nat.pow_lt_pow_right (by decide) hmod
  have hone : Gives ro s (.const 1) 1 :=
    Gives.constant ro s (by have hh : a < 2^a := Nat.lt_two_pow_self; omega)
  have hshift : Gives ro s (bin .left (.const 1) (offset a)) (2^(i%a)) := by
    have hshiftbound : 1 <<< (i%a) < 2^a := by
      rw [Nat.shiftLeft_eq]
      simpa using hpow
    have hh := hone.shl hoff hshiftbound
    simpa [Nat.shiftLeft_eq] using hh
  have hmask : Gives ro s (prefixMask a) (2^(i%a)-1) := by
    have hh : Gives ro s (bin .left (.const 1) (offset a)) ((2^(i%a)-1)+1) := by
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos _)))]
      exact hshift
    simpa [prefixMask] using hh.pred
  have hprefixlt : prefixWord k bs i (i/a) < 2^a := by
    unfold prefixWord
    let chunk := (bs.drop ((i/a)*wordWidth k)).take
      (min (wordWidth k) (i-(i/a)*wordWidth k))
    have he := Packet.encode_lt chunk
    have hlen : chunk.length ≤ a := by
      dsimp [chunk]
      rw [List.length_take]
      exact (Nat.min_le_left _ _).trans (Nat.min_le_left _ _ |>.trans_eq hk)
    exact he.trans_le (Nat.pow_le_pow_right (by decide) hlen)
  have haddr : p+i/a < localSize a := by omega
  have hreadAny := Gives.any ro s (read (address k (cell pReg)))
  have hmasked : Gives ro s (bin .mask (read (address k (cell pReg))) (prefixMask a))
      (prefixWord k bs i (i/a) &&& wordMask (i%a)) := by
    by_cases hz : i%a=0
    · have hpref0 : prefixWord k bs i (i/a)=0 := by
        unfold prefixWord
        have hd : (i/a)*a+i%a=i := by
          simpa only [Nat.mul_comm (a) (i/a)] using (Nat.div_add_mod i a)
        rw [show i - (i/a)*wordWidth k = 0 by rw [hk]; omega]
        simp [encode]
      have hmask0 : Gives ro s (prefixMask a) 0 := by
        simpa [hz] using hmask
      have hh := hreadAny.mask hmask0
      simpa [hpref0, hz, wordMask] using hh
    · have hdivCurrent : i/a < Timeout.blocks k i := by
        by_contra hb
        have hle : Timeout.blocks k i ≤ i/a := Nat.le_of_not_gt hb
        have hm : Timeout.blocks k i * a ≤ (i/a)*a := Nat.mul_le_mul_right a hle
        have hc := Timeout.blocks_cover k i
        have hc' : i ≤ Timeout.blocks k i * a := by simpa [hk] using hc
        have hd : (i/a)*a+i%a=i := by simpa only [Nat.mul_comm (a) (i/a)] using
          (Nat.div_add_mod i a)
        have hzpos : 0 < i%a := Nat.pos_of_ne_zero hz
        omega
      have hpre := hprefix (i/a) hdivCurrent
      have hread : Gives ro s (read (address k (cell pReg)))
          (prefixWord k bs i (i/a)) := hptr.localWord haddr hpre hprefixlt
      simpa [wordMask] using hread.mask hmask
  have hshiftbound : (bs[i]'hi).toNat <<< (i%a) < 2^a := by
    cases bs[i] with
    | false => simp [Nat.shiftLeft_eq]
    | true => simpa [Nat.shiftLeft_eq] using hpow
  have hbitShift := hbit.shl hoff hshiftbound
  have hval := hmasked.join hbitShift
  rw [← prefixWord_step_current i hk hi] at hval
  simpa [writeExpr] using hval

theorem writeBit_runs (k pReg p i : ℕ) (bit : Expr)
    (hk : wordWidth k = a) (hpReg : pReg < localSize a) (hiReg : 15 < localSize a)
    (hfit : p + Timeout.blocks k bs.length ≤ localSize a)
    (hstack : localSize a + bit.depth + 5 ≤ half a)
    (hi : i < bs.length) (hp : Countdown.Value s pReg p)
    (hidx : Countdown.Value s 15 i) (hprefix : PackedPrefix s k p bs i)
    (hbit : Gives ro s bit (bs[i]'hi).toNat) :
    (writeBit a k pReg bit).Runs ro s (bit.cost+47)
      (AgreeBelow (localSize a)
        (Function.update s (wordOfNat (a-1) (p+i/a))
          (wordOfNat a (prefixWord k bs (i+1) (i/a)))) ) := by
  let ptr := address k (cell pReg)
  let val := writeExpr a k pReg bit
  have hdivlt : i/a < Timeout.blocks k bs.length := by
    by_contra hb
    have hle : Timeout.blocks k bs.length ≤ i/a := Nat.le_of_not_gt hb
    have hm : Timeout.blocks k bs.length*a ≤ (i/a)*a := Nat.mul_le_mul_right a hle
    have hc := Timeout.blocks_cover k bs.length
    have hc' : bs.length ≤ Timeout.blocks k bs.length*a := by simpa [hk] using hc
    have hd : (i/a)*a+i%a=i := by simpa only [Nat.mul_comm (a) (i/a)] using
      (Nat.div_add_mod i a)
    omega
  have hdepth : Expr.assignDepth ptr val ≤ bit.depth+5 := by
    unfold Expr.assignDepth
    apply Nat.max_le.mpr
    constructor
    · apply Nat.max_le.mpr
      constructor
      · simp [ptr, address, index, Expr.depth, Expr.cell]
      · have hv : val.depth ≤ bit.depth + 4 := by
          simp [val, writeExpr, address, index, offset, prefixMask,
            Expr.depth, Expr.cell, Expr.dec]
        omega
    · omega
  have hspace : localSize a + Expr.assignDepth ptr val ≤ half a :=
    (Nat.add_le_add_left hdepth (localSize a)).trans hstack
  have hrun := Expr.assign_run ptr val ro (AgreeBelow.refl (localSize a) s) hspace
  have hptrVal : Gives ro s ptr (p+i/a) := by
    have hbase := Countdown.read ro hpReg hp
    have hidxG := Countdown.read ro hiReg hidx
    have hklt : k < 2^a := by
      have hka : k < wordWidth k := by simpa [wordWidth] using Nat.lt_two_pow_self
      rw [hk] at hka
      exact hka.trans Nat.lt_two_pow_self
    have hconst := Gives.constant ro s hklt
    have hshift := hidxG.shr hconst
    have heq : i / 2^k = i/a := by rw [← hk, wordWidth]
    have hshift' : Gives ro s (bin .right (cell 15) (.const k)) (i/2^k) := by
      simpa [cell, Nat.shiftRight_eq_div_pow] using hshift
    have hdiv : Gives ro s (bin .right index (.const k)) (i/a) := by
      simpa [index, heq] using hshift'
    have hbound : p+i/a < 2^a := by
      have : p+i/a < localSize a := by omega
      exact this.trans_le (localSize_le_word a)
    simpa [ptr, address] using hbase.add hdiv hbound
  have hvalG := writeExpr_gives k pReg p i bit hk hpReg hiReg hfit hi hp hidx hprefix hbit
  have htarget : assign ro s ptr val =
      Function.update s (wordOfNat (a-1) (p+i/a))
        (wordOfNat a (prefixWord k bs (i+1) (i/a))) := by
    unfold assign
    have haddr : p+i/a < localSize a := by omega
    have hsmall : p+i/a < 2^a := by
      exact haddr.trans_le (localSize_le_word a)
    rw [hptrVal.word, word_val hsmall]
    rw [localAddr_eq haddr, hvalG.word]
  have hcost : ptr.cost + val.cost + 3 = bit.cost + 47 := by
    simp [ptr, val, writeExpr, address, offset, prefixMask,
      Expr.cost, Expr.cell, index, Expr.dec]
    omega
  rw [← hcost]
  apply hrun.map
  intro u hu
  simpa [htarget] using hu

theorem writeBit_effect (k pReg p i : ℕ) (bit : Expr)
    (hk : wordWidth k = a) (hpReg : pReg < localSize a) (hiReg : 15 < localSize a)
    (hfit : p + Timeout.blocks k bs.length ≤ localSize a)
    (hstack : localSize a + bit.depth + 5 ≤ half a)
    (hi : i < bs.length) (hp : Countdown.Value s pReg p)
    (hidx : Countdown.Value s 15 i) (hprefix : PackedPrefix s k p bs i)
    (hbit : Gives ro s bit (bs[i]'hi).toNat) :
    Effect (writeBit a k pReg bit) ro s (bit.cost+47)
      (Function.update s (wordOfNat (a-1) (p+i/a))
        (wordOfNat a (prefixWord k bs (i+1) (i/a)))) 1 := by
  let ptr := address k (cell pReg)
  let val := writeExpr a k pReg bit
  have hdivlt : i/a < Timeout.blocks k bs.length := by
    by_contra hb
    have hle : Timeout.blocks k bs.length ≤ i/a := Nat.le_of_not_gt hb
    have hm : Timeout.blocks k bs.length*a ≤ (i/a)*a := Nat.mul_le_mul_right a hle
    have hc := Timeout.blocks_cover k bs.length
    have hc' : bs.length ≤ Timeout.blocks k bs.length*a := by simpa [hk] using hc
    have hd : (i/a)*a+i%a=i := by simpa only [Nat.mul_comm (a) (i/a)] using
      (Nat.div_add_mod i a)
    omega
  have haddr : p+i/a < localSize a := by omega
  have hdepth : Expr.assignDepth ptr val ≤ bit.depth+5 := by
    unfold Expr.assignDepth
    apply Nat.max_le.mpr
    constructor
    · apply Nat.max_le.mpr
      constructor
      · simp [ptr, address, index, Expr.depth, Expr.cell]
      · have hv : val.depth ≤ bit.depth + 4 := by
          simp [val, writeExpr, address, index, offset, prefixMask,
            Expr.depth, Expr.cell, Expr.dec]
        omega
    · omega
  have hspace : localSize a + Expr.assignDepth ptr val ≤ half a :=
    (Nat.add_le_add_left hdepth (localSize a)).trans hstack
  have hbase := Countdown.read ro hpReg hp
  have hidxG := Countdown.read ro hiReg hidx
  have hklt : k < 2^a := by
    have hka : k < wordWidth k := by simpa [wordWidth] using Nat.lt_two_pow_self
    rw [hk] at hka
    exact hka.trans Nat.lt_two_pow_self
  have hshift := hidxG.shr (Gives.constant ro s hklt)
  have heq : i / 2^k = i/a := by rw [← hk, wordWidth]
  have hshift' : Gives ro s (bin .right (cell 15) (.const k)) (i/2^k) := by
    simpa [cell, Nat.shiftRight_eq_div_pow] using hshift
  have hdiv : Gives ro s (bin .right index (.const k)) (i/a) := by
    simpa [index, heq] using hshift'
  have hbound : p+i/a < 2^a :=
    haddr.trans_le (localSize_le_word a)
  have hptrVal : Gives ro s ptr (p+i/a) := by
    simpa [ptr, address] using hbase.add hdiv hbound
  have hvalG := writeExpr_gives k pReg p i bit hk hpReg hiReg hfit hi hp hidx hprefix hbit
  have htarget : assign ro s ptr val =
      Function.update s (wordOfNat (a-1) (p+i/a))
        (wordOfNat a (prefixWord k bs (i+1) (i/a))) := by
    unfold assign
    have hsmall : p+i/a < 2^a := haddr.trans_le (localSize_le_word a)
    rw [hptrVal.word, word_val hsmall]
    rw [localAddr_eq haddr, hvalG.word]
  have hcost : ptr.cost + val.cost + 3 = bit.cost + 47 := by
    simp [ptr, val, writeExpr, address, offset, prefixMask,
      Expr.cost, Expr.cell, index, Expr.dec]
    omega
  have hwrite := Effect.write ptr val ro s hspace
  rw [hcost] at hwrite
  have hagree : AgreeBelow (localSize a) (assign ro s ptr val)
      (Function.update s (wordOfNat (a-1) (p+i/a))
        (wordOfNat a (prefixWord k bs (i+1) (i/a)))) := by
    rw [htarget]
    exact AgreeBelow.refl _ _
  have hfinal := hwrite.congr hagree.symm
  simpa [writeBit, ptr, val] using hfinal

theorem bitBody_effect (k p i frameStart : ℕ) (bit : Expr)
    (hk : wordWidth k = a) (hfit : p + Timeout.blocks k bs.length ≤ localSize a)
    (hstack : localSize a + bit.depth + 5 ≤ half a)
    (hframe : 16 ≤ frameStart) (hpframe : frameStart ≤ p)
    (hreg : 15 < localSize a) (hilen : i < bs.length)
    (h13 : Countdown.Value s 13 p) (h14 : Countdown.Value s 14 bs.length)
    (h12 : Countdown.Value s 12 (bs.length-i))
    (h15 : Countdown.Value s 15 i) (hpre : PackedPrefix s k p bs i)
    (hbit : Gives ro s bit (bs[i]'hilen).toNat) :
    Effect (bitBody a k 13 bit) ro s (bit.cost+67)
      (stepState k p bs.length i bs s) 1 := by
  have h13local : 13 < localSize a := by omega
  have h12local : 12 < localSize a := by omega
  have h14local : 14 < localSize a := by omega
  have h15local : 15 < localSize a := by omega
  have hq : i/a < Timeout.blocks k bs.length := index_lt_blocks hk hilen
  have haddr : p+i/a < localSize a := by omega
  have hdestge : 16 ≤ p+i/a := hframe.trans (hpframe.trans (Nat.le_add_right p (i/a)))
  have hne12 : 12 ≠ p+i/a := by omega
  have hne13 : 13 ≠ p+i/a := by omega
  have hne14 : 14 ≠ p+i/a := by omega
  let v1 := Function.update s (wordOfNat (a-1) (p+i/a))
    (wordOfNat a (prefixWord k bs (i+1) (i/a)))
  let v2 := Expr.set v1 15 (i+1)
  let v3 := Expr.set v2 12 (bs.length-(i+1))
  have hwrite : Effect (writeBit a k 13 bit) ro s (bit.cost+47) v1 1 := by
    simpa [v1] using writeBit_effect k 13 p i bit hk h13local h15local hfit hstack
      hilen h13 h15 hpre hbit
  have h12v1 : Countdown.Value v1 12 (bs.length-i) :=
    value_update_ne h12local haddr hne12 h12 _
  have h13v1 : Countdown.Value v1 13 p := value_update_ne h13local haddr hne13 h13 _
  have h14v1 : Countdown.Value v1 14 bs.length :=
    value_update_ne h14local haddr hne14 h14 _
  have h15v1 : Countdown.Value v1 15 i := value_update_ne h15local haddr (by omega) h15 _
  have hlenLt : bs.length < 2^a := by
    have hv := (v1 (wordOfNat (a-1) 14)).isLt
    have heq : (v1 (wordOfNat (a-1) 14)).val = bs.length := h14v1
    omega
  have hidxLt : i+1 < 2^a := by omega
  have hplus : Gives ro v1 (bin .plus (cell 15) (.const 1)) (i+1) := by
    have hc := Countdown.read ro h15local h15v1
    have ho : Gives ro v1 (.const 1) 1 := Gives.constant ro v1 (by omega)
    exact hc.add ho hidxLt
  have hsmall : localSize a + 3 ≤ half a := by
    have hd := Expr.depth_pos bit
    omega
  have hincDepth : Expr.assignDepth (.const 15) (bin .plus (cell 15) (.const 1)) ≤ 3 := by
    simp [Expr.assignDepth, Expr.depth, Expr.cell]
  have hincTarget : assign ro v1 (.const 15) (bin .plus (cell 15) (.const 1)) = v2 := by
    unfold assign v2 Expr.set
    have hconst : eval ro v1 (.const 15) = wordOfNat a 15 := rfl
    rw [hconst]
    have hval : (wordOfNat a 15).val = 15 := word_val (h15local.trans_le (localSize_le_word a))
    rw [hval, localAddr_eq h15local, hplus.word]
  have hinc0 := Effect.write (.const 15) (bin .plus (cell 15) (.const 1)) ro v1
    (le_trans (Nat.add_le_add_left hincDepth (localSize a)) hsmall)
  have hinc : Effect incrementIndex ro v1 10 v2 1 := by
    have hagree : AgreeBelow (localSize a) v2
        (assign ro v1 (.const 15) (bin .plus (cell 15) (.const 1))) := by
      rw [hincTarget]
      exact AgreeBelow.refl _ _
    have hh := hinc0.congr hagree
    simpa [incrementIndex, Expr.assign_size, Expr.cost, Expr.cell] using hh
  have h12v2 : Countdown.Value v2 12 (bs.length-i) :=
    value_update_ne h12local h15local (by omega) h12v1 _
  have h12succ : bs.length-i = (bs.length-(i+1))+1 := by omega
  have h12v2' : Countdown.Value v2 12 ((bs.length-(i+1))+1) := by
    simpa [h12succ] using h12v2
  have hdec : Effect (Countdown.decrement a 12) ro v2 10 v3 1 := by
    have hh := Countdown.tick ro h12local h12v2' hsmall
    simpa [v3, Countdown.decrement] using hh
  have hh := hwrite.seq (hinc.seq hdec)
  simpa [bitBody, incrementIndex, Countdown.decrement, stepState, v1, v2, v3,
    Expr.set, Nat.add_assoc] using hh

theorem pack_run (k p row frameStart : ℕ) (bit : Expr) (Inv : Data a → Prop)
    (stable : ∀ ⦃u v⦄, Inv u → RangeAgree 16 frameStart u v → Inv v)
    (hk : wordWidth k = a) (hfit : p + Timeout.blocks k bs.length ≤ localSize a)
    (hframe : 16 ≤ frameStart) (hpframe : frameStart ≤ p)
    (hreg : 15 < localSize a)
    (hstack : localSize a + bit.depth + 5 ≤ half a)
    (hInv : Inv s) (h8 : Countdown.Value s 8 row)
    (h13 : Countdown.Value s 13 p) (h14 : Countdown.Value s 14 bs.length)
    (hbit : ∀ i (u : Data a), (hi : i < bs.length) → Inv u →
      Countdown.Value u 8 row → Countdown.Value u 15 i →
      Gives ro u bit (bs[i]'hi).toNat) :
    ∃ t, Effect (pack (a := a) k 13 14 bit) ro s
        (bs.length * (bit.cost+72) + 18) t 1 ∧
      PackOutput frameStart row p k bs Inv s t := by
  have h8local : 8 < localSize a := by omega
  have h12local : 12 < localSize a := by omega
  have h13local : 13 < localSize a := by omega
  have h14local : 14 < localSize a := by omega
  have h15local : 15 < localSize a := by omega
  have hsmall : localSize a + 3 ≤ half a := by
    have hd := Expr.depth_pos bit
    omega
  let s1 := Expr.set s 12 bs.length
  let s0 := Expr.set s1 15 0
  have hlenG : Gives ro s (cell 14) bs.length := Countdown.read ro h14local h14
  have hinit1Target : assign ro s (.const 12) (cell 14) = s1 := by
    unfold assign s1 Expr.set
    have hpval : (wordOfNat a 12).val = 12 :=
      word_val (h12local.trans_le (localSize_le_word a))
    rw [show eval ro s (.const 12) = wordOfNat a 12 by rfl, hpval,
      localAddr_eq h12local, hlenG.word]
  have hinit1 : Effect (initRemaining 14) ro s 8 s1 1 := by
    have hh := Effect.write (.const 12) (cell 14) ro s
      (by simpa [Expr.assignDepth, Expr.depth, Expr.cell] using hsmall)
    have hagree : AgreeBelow (localSize a) s1 (assign ro s (.const 12) (cell 14)) := by
      rw [hinit1Target]
      exact AgreeBelow.refl _ _
    have hh := hh.congr hagree
    simpa [initRemaining, Expr.assign_size, Expr.cost, Expr.cell] using hh
  have hinit2Target : assign ro s1 (.const 15) (.const 0) = s0 := by
    unfold assign s0 Expr.set
    have hpval : (wordOfNat a 15).val = 15 :=
      word_val (h15local.trans_le (localSize_le_word a))
    rw [show eval ro s1 (.const 15) = wordOfNat a 15 by rfl, hpval,
      localAddr_eq h15local]
    simp [Expr.eval]
  have hinit2 : Effect initIndex ro s1 5 s0 1 := by
    have hh := Effect.write (.const 15) (.const 0) ro s1
      (by simpa [Expr.assignDepth, Expr.depth] using hsmall)
    have hagree : AgreeBelow (localSize a) s0 (assign ro s1 (.const 15) (.const 0)) := by
      rw [hinit2Target]
      exact AgreeBelow.refl _ _
    have hh := hh.congr hagree
    simpa [initIndex, Expr.assign_size, Expr.cost] using hh
  have hinitRA1 : RangeAgree 16 frameStart s s1 := by
    simpa [s1, Expr.set] using RangeAgree.update
      (RangeAgree.refl 16 frameStart s) (j := wordOfNat (a-1) 12)
      (Or.inl (by rw [word_val (h12local.trans_le (localSize_le a))]; omega))
      (wordOfNat a bs.length)
  have hinitRA : RangeAgree 16 frameStart s s0 := by
    have hh := RangeAgree.update hinitRA1 (j := wordOfNat (a-1) 15)
      (Or.inl (by rw [word_val (h15local.trans_le (localSize_le a))]; omega))
      (wordOfNat a 0)
    simpa [s0, Expr.set] using hh
  have hInv0 : Inv s0 := stable hInv hinitRA
  have h8_0 : Countdown.Value s0 8 row := by
    have h8_1 : Countdown.Value s1 8 row := value_update_ne h8local h12local (by decide) h8 _
    exact value_update_ne h8local h15local (by decide) h8_1 _
  have h13_0 : Countdown.Value s0 13 p := by
    have h13_1 : Countdown.Value s1 13 p := value_update_ne h13local h12local (by decide) h13 _
    exact value_update_ne h13local h15local (by decide) h13_1 _
  have h14_0 : Countdown.Value s0 14 bs.length := by
    have h14_1 : Countdown.Value s1 14 bs.length := value_update_ne h14local h12local (by decide) h14 _
    exact value_update_ne h14local h15local (by decide) h14_1 _
  have hlenLt : bs.length < 2^a := by
    change (s (wordOfNat (a-1) 14)).val = bs.length at h14
    exact h14.symm.trans_lt (s (wordOfNat (a-1) 14)).isLt
  have h12_1 : Countdown.Value s1 12 bs.length := Countdown.self s 12 hlenLt
  have h12_0 : Countdown.Value s0 12 bs.length :=
    Countdown.other h12_1 0 h12local h15local (by decide)
  have h15_0 : Countdown.Value s0 15 0 := Countdown.self s1 15 (by omega)
  let states : ℕ → Data a := fun j => afterBits k p bs.length bs s0 (bs.length-j)
  have hstate (j : ℕ) (hj : j ≤ bs.length) :
      Inv (states j) ∧ Countdown.Value (states j) 8 row ∧
      Countdown.Value (states j) 13 p ∧ Countdown.Value (states j) 14 bs.length ∧
      Countdown.Value (states j) 12 j ∧ Countdown.Value (states j) 15 (bs.length-j) ∧
      PackedPrefix (states j) k p bs (bs.length-j) ∧
      RangeAgree 16 frameStart s0 (states j) := by
    have hh := afterBits_invariant (s := s0) k p row frameStart bs Inv stable hk hfit
      hframe hpframe hreg hInv0 h8_0 h13_0 h14_0 h12_0 h15_0
      (bs.length-j) (by omega)
    have hsub : bs.length-(bs.length-j)=j := by omega
    simpa [states, hsub] using hh
  have hcount : ∀ j ≤ bs.length, Countdown.Value (states j) 12 j := by
    intro j hj
    exact (hstate j hj).2.2.2.2.1
  have hbody : ∀ j < bs.length,
      Effect (bitBody a k 13 bit) ro (states (j+1)) (bit.cost+67) (states j) 1 := by
    intro j hj
    let i := bs.length-(j+1)
    have hj1 : j+1 ≤ bs.length := by omega
    have hs := hstate (j+1) hj1
    rcases hs with ⟨hInvI, h8I, h13I, h14I, h12I, h15I, hpreI, hRAI⟩
    have hilen : i < bs.length := by dsimp [i]; omega
    have hbitI : Gives ro (states (j+1)) bit (bs[i]'hilen).toNat :=
      hbit i (states (j+1)) hilen hInvI h8I h15I
    have h12I' : Countdown.Value (states (j+1)) 12 (bs.length-i) := by
      have heq : bs.length-i = j+1 := by dsimp [i]; omega
      simpa [heq] using h12I
    have hstep := bitBody_effect k p i frameStart bit hk hfit hstack hframe hpframe
      hreg hilen h13I h14I h12I' h15I hpreI hbitI
    have hidx1 : bs.length-(j+1)=i := rfl
    have hidx2 : bs.length-j=i+1 := by dsimp [i]; omega
    simpa [states, i, hidx1, hidx2, afterBits] using hstep
  have hloop0 := Countdown.constant (ro := ro) (i := 12) (n := bs.length)
    h12local (by omega) states (fun _ => 1) hcount hbody
  have hstatesN : states bs.length = s0 := by simp [states, afterBits]
  have hloop : Effect (Fragment.loop (Expr.user a (cell 12)) (Expr.first a)
      (bitBody a k 13 bit)) ro s0
      (bs.length*(bit.cost+72)+5) (states 0) 1 := by
    simpa [Countdown.loop, Effect.whileNZ, Expr.user, Expr.first, hstatesN,
      show 5*(bs.length+1)+bs.length*(bit.cost+67) = bs.length*(bit.cost+72)+5 by ring]
      using hloop0
  have hrun := hinit1.seq (hinit2.seq hloop)
  let t := states 0
  have htime : 8 + (5 + (bs.length*(bit.cost+72)+5)) =
      bs.length*(bit.cost+72)+18 := by omega
  have hEffect : Effect (pack (a := a) k 13 14 bit) ro s
      (bs.length*(bit.cost+72)+18) t 1 := by
    simpa [pack, t, initRemaining, initIndex, htime] using hrun
  have hfinal := hstate 0 (Nat.zero_le _)
  rcases hfinal with ⟨hInvT, h8T, h13T, h14T, h12T, h15T, hpreT, hRAT⟩
  have hTape : Slices.Tape t k p bs := by
    refine ⟨hfit, ?_⟩
    intro w hw
    have hh := hpreT w (by simpa using hw)
    rw [Nat.sub_zero, prefixWord_final w bs.length rfl] at hh
    simpa [t, states] using hh
  have houtside : ∀ j : Addr a, j.val < localSize a →
      j ≠ wordOfNat (a-1) 12 → j ≠ wordOfNat (a-1) 15 →
      (j.val < p ∨ p + Timeout.blocks k bs.length ≤ j.val) → t j = s j := by
    intro j hj h12j h15j hout
    have hh := afterBits_outside k p bs.length bs hk hfit s0 bs.length (Nat.le_refl _)
      j hj h12j h15j hout
    have hinitOutside : s0 j = s j := by
      simp [s0, s1, Expr.set, Function.update_of_ne h15j, Function.update_of_ne h12j]
    simpa [t, states] using hh.trans hinitOutside
  have hRAfinal : RangeAgree 16 frameStart s t := hinitRA.trans hRAT
  exact ⟨t, hEffect, hInvT, h8T, h13T, h14T, h12T, h15T, hTape, houtside, hRAfinal⟩


end SuperlinearMcsp.WordBlock.VM.External
