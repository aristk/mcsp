/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMArith
import SuperlinearMcsp.VMSharedStreams

/-!
# Reading unaligned fragments through two bounded VM word accesses
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Slices

open ProgramISA WordRead SharedStreams Expr Streams
open scoped Classical

variable {a k p i n : ℕ} {ro s : Data a} {bs : Bits} {x : Expr} {b : Span}

/-- A pointer names a packed consecutive region. Empty streams need no cell. -/
structure Tape (s : Data a) (k base : ℕ) (bs : Bits) : Prop where
  fits : base + Timeout.blocks k bs.length ≤ localSize a
  data : ∀ i, i < Timeout.blocks k bs.length →
    s (wordOfNat (a-1) (base+i)) = wordOfNat a (wordBitsAt k bs i)

/-- The six word values depend only on a span. They can be precomputed
alongside its offset and length in the rank table. -/
inductive Param where
  | address | off | gap | low | high | len
  deriving DecidableEq, Fintype

def part (k : ℕ) (b : Span) : Param → ℕ
  | .address => wordAddress k b.offset
  | .off => wordOffset k b.offset
  | .gap => wordWidth k - wordOffset k b.offset
  | .low => wordMask b.len
  | .high => wordMask (b.len - (wordWidth k - wordOffset k b.offset))
  | .len => b.len

def lword (x : Expr) (q : Param → Expr) := read (bin .plus x (q .address))
def hword (x : Expr) (q : Param → Expr) :=
  read (bin .plus (bin .plus x (q .address)) (.const 1))

def get (x : Expr) (q : Param → Expr) :=
  bin .join (bin .mask (bin .right (lword x q) (q .off)) (q .low))
    (bin .left (bin .mask (hword x q) (q .high)) (q .gap))

theorem wordMask_lt (n : ℕ) : wordMask n < 2 ^ n := by
  have := Nat.two_pow_pos n
  unfold wordMask
  omega

theorem part_lt (hk : wordWidth k = a) (hb : b.offset < 2^a) (hn : b.len ≤ a) (j : Param) :
    part k b j < 2 ^ a := by
  have hw : a < 2^a := Nat.lt_two_pow_self
  have ho := offset_lt k b.offset
  cases j with
  | address => exact (Nat.shiftRight_le ..).trans_lt hb
  | off => exact ho.trans (hk ▸ hw)
  | gap => exact (Nat.sub_le _ _).trans_lt (hk ▸ hw)
  | low => exact (wordMask_lt _).trans_le (Nat.pow_le_pow_right (by decide) hn)
  | high =>
    exact (wordMask_lt _).trans_le (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans hn))
  | len => exact hn.trans_lt hw

theorem next_block {i : ℕ} (h : i * wordWidth k < n) :
    i < Timeout.blocks k n := by
  have hl := Timeout.blocks_cover k n
  exact Nat.lt_of_mul_lt_mul_right (h.trans_le hl)

theorem low_block (h : b.offset+b.len ≤ bs.length) (hpos : 0 < b.len) :
    wordAddress k b.offset < Timeout.blocks k bs.length := by
  apply next_block
  have := wordAddress_offset k b.offset
  omega

theorem high_block (h : b.offset+b.len ≤ bs.length)
    (hpos : wordWidth k - wordOffset k b.offset < b.len) :
    wordAddress k b.offset + 1 < Timeout.blocks k bs.length := by
  apply next_block
  rw [Nat.succ_mul]
  have := wordAddress_offset k b.offset
  omega

theorem Tape.load (ht : Tape s k p bs) (hk : wordWidth k = a)
    (hx : Gives ro s x (p+i)) (hi : i < Timeout.blocks k bs.length) :
    Gives ro s (.read x) (wordBitsAt k bs i) := by
  have := ht.fits
  exact hx.localWord (by omega) (ht.data i hi) (hk ▸ wordBitsAt_lt _ _ _)

theorem shift_bound {t gap len : ℕ} (hn : len ≤ a) (hg : gap ≤ a) :
    (t &&& wordMask (len-gap)) <<< gap < 2^a := by
  have hv : t &&& wordMask (len-gap) < 2^(len-gap) :=
    Nat.and_le_right.trans_lt (wordMask_lt _)
  rw [Nat.shiftLeft_eq]
  apply (Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos gap)).trans_le
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem low_mask {v off len : ℕ} (hv : v < 2 ^ a) (h : a-off ≤ len) (ho : off ≤ a) :
    (v >>> off) &&& wordMask len = v >>> off := by
  rw [wordMask,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt]
  rw [Nat.shiftRight_eq_div_pow]
  apply Nat.div_lt_of_lt_mul
  rw [← pow_add]
  exact hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem extract (ht : Tape s k p bs) (hk : wordWidth k = a)
    (hb : b.offset+b.len ≤ bs.length) (hn : b.len ≤ a)
    {q : Param → Expr} (hx : Gives ro s x p) (hq : ∀ j, Gives ro s (q j) (part k b j)) :
    Gives ro s (get x q) (readFragment bs k b.offset b.len) := by
  have hp := ht.fits
  have ha : 0 < a := hk ▸ Nat.two_pow_pos k
  let addr := wordAddress k b.offset
  let off := wordOffset k b.offset
  let gap := wordWidth k - off
  have hg : gap ≤ a := (Nat.sub_le _ _).trans_eq hk
  let lo := eval ro s (lword x q)
  let hi := eval ro s (hword x q)
  have he := ((Gives.any ro s (lword x q)).shr (hq .off)).mask (hq .low)
  have he' := ((Gives.any ro s (hword x q)).mask (hq .high)).shl (hq .gap)
    (shift_bound hn hg)
  have hboth := he.join he'
  change Gives ro s (get x q)
    (((lo.val >>> off) &&& wordMask b.len) ||| ((hi.val &&& wordMask (b.len - gap)) <<< gap))
    at hboth
  have hsmall := localSize_le_word a
  have hl (h : 0 < b.len) : lo.val = wordBitsAt k bs addr := by
    have hu : addr < Timeout.blocks k bs.length := low_block hb h
    exact ht.load hk (hx.add (hq .address) (show p+addr < 2^a by omega)) hu
  have hh (h : gap < b.len) : hi.val = wordBitsAt k bs (addr+1) := by
    have hu : addr+1 < Timeout.blocks k bs.length := high_block hb h
    have hadd := hx.add (hq .address) (show p+addr < 2^a by omega)
    have h1 := Gives.constant ro s (show 1 < 2^a by exact lt_of_le_of_lt ha Nat.lt_two_pow_self)
    have hplus := hadd.add h1 (show p+addr+1 < 2^a by omega)
    rw [Nat.add_assoc] at hplus
    exact ht.load hk hplus hu
  rw [readFragment,fetch]
  simp only [readWord_eq_wordBitsAt]
  by_cases hz : b.len = 0
  · simpa [hz,wordMask] using hboth
  rw [ite_eq_right hz]
  change Gives ro s (get x q) (if b.len ≤ gap then
    (wordBitsAt k bs addr >>> off) &&& wordMask b.len
    else (wordBitsAt k bs addr >>> off) ||| ((wordBitsAt k bs (addr+1) &&& wordMask
      (b.len-gap)) <<< gap))
  by_cases h : b.len ≤ gap
  · rw [ite_eq_left h]
    simpa [hl (by omega),Nat.sub_eq_zero_of_le h,show wordMask 0 = 0 by rfl] using hboth
  · rw [ite_eq_right h]
    have ho : off ≤ a := (offset_lt k b.offset).le.trans_eq hk
    have heq : a-off ≤ b.len := by unfold gap at h;omega
    rw [low_mask lo.isLt heq ho,hl (by omega),hh (by omega)] at hboth
    exact hboth

end SuperlinearMcsp.WordBlock.VM.Slices
