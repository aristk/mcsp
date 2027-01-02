/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMSlices
import SuperlinearMcsp.VMCounter
import SuperlinearMcsp.ColumnIndex

/-!
# One-word reads of aligned groups of binary choices
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

def chunk (k p n : ℕ) (x : Expr) : Expr :=
  let word := bin .right x (.const k)
  let off := bin .mask x (.const (wordMask k))
  bin .mask (bin .right (read (bin .plus (.const p) word)) off) (.const (wordMask n))

theorem aligned {r n : ℕ} (h : n ∣ wordWidth k) (hr : n ∣ r) :
    wordOffset k r + n ≤ wordWidth k := by
  have hd : n ∣ wordOffset k r := by
    rw [wordOffset,wordMask,Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.dvd_mod_iff h).mpr hr
  have hi := offset_lt k r
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (offset_lt k r)) (Nat.dvd_sub h hd)
  omega

theorem chunk_bits {r n : ℕ} (bs : Bits) (h : wordOffset k r+n ≤ wordWidth k) :
    ((wordBitsAt k bs (wordAddress k r) >>> wordOffset k r) &&& wordMask n) =
      encode ((bs.drop r).take n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← readWord_eq_wordBitsAt,wordMask,Nat.and_two_pow_sub_one_eq_mod,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,readWord_testBit,encode_slice_testBit]
  by_cases hi : i < n
  · rw [decide_eq_true hi,Bool.true_and,ite_eq_left (by omega),ite_eq_left hi,← add_assoc,wordAddress_offset]
  · rw [decide_eq_false hi,Bool.false_and,ite_eq_right hi]

theorem chunk_reads {bs : Bits} {r : ℕ} {x : Expr}
    (ht : Slices.Tape s k p bs) (hk : wordWidth k = a)
    (hx : Gives ro s x r) (hr : r+n ≤ bs.length) (h : n ∣ wordWidth k) (hl : n ∣ r)
    (hn : 0 < n) :
    Gives ro s (chunk k p n x) (encode ((bs.drop r).take n)) := by
  have hi : wordAddress k r < Timeout.blocks k bs.length := by
    apply Slices.next_block
    have := wordAddress_offset k r
    omega
  have ha : a < 2 ^ a := Nat.lt_two_pow_self
  have hk' : k < a := hk ▸ Nat.lt_two_pow_self
  have hn' : n ≤ a := hk ▸ Nat.le_of_dvd (Nat.two_pow_pos _) h
  have hw : p+wordAddress k r < 2 ^ a :=
    lt_of_lt_of_le (Nat.add_lt_add_left hi _) (ht.fits.trans (localSize_le_word a))
  have hd := hx.shr (Gives.constant ro s (hk'.trans ha))
  have hoff := hx.mask (Gives.constant ro s
    ((Slices.wordMask_lt k).trans_le (Nat.pow_le_pow_right (by decide) hk'.le)))
  rw [← chunk_bits (k := k) bs (aligned h hl)]
  have hp := Gives.constant ro s (show p < 2 ^ a by omega)
  exact ((ht.load hk (hp.add hd hw) hi).shr hoff).mask (Gives.constant ro s
    ((Slices.wordMask_lt n).trans_le (Nat.pow_le_pow_right (by decide) hn')))

open BundleIndex

def start [Fintype S] (L j : ℕ) (b : S) (i : Word g) :=
  2 ^ L * (Fintype.equivFin S b).val + i.val * 2 ^ j

def packed [Fintype S] (z : Column.Tape S L) := List.ofFn (flat L z)

theorem start_le [Fintype S] (h : L = g+j) (b : S) (i : Word g) :
    start L j b i + 2^j ≤ Fintype.card S * 2 ^ L := by
  rw [start,add_assoc,← Nat.succ_mul,Nat.mul_comm (Fintype.card S)]
  have hi := Nat.mul_le_mul_right (2^j) i.isLt
  have hb := Nat.mul_le_mul_left (2^L) (Fintype.equivFin S b).isLt
  rw [Nat.mul_succ] at hb
  refine le_trans (Nat.add_le_add_left ?_ _) hb
  exact hi.trans_eq (by rw [← pow_add,h])

theorem start_dvd [Fintype S] (h : L = g+j) (b : S) (i : Word g) :
    2^j ∣ start L j b i :=
  dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : j ≤ L)) _) (dvd_mul_left _ _)

def row [Fintype S] (j : ℕ) (z : Column.Tape S L) (b : S) (i : Word g) :=
  encode (((packed z).drop (start L j b i)).take (2^j))

theorem row_bit [Fintype S] (h : L = g+j) (z : Column.Tape S L) (b : S) (i : Word g)
    (v : Word j) : (row j z b i).testBit v.val = z b (join h (i,v)) := by
  let k := finProdFinEquiv (Fintype.equivFin S b,join h (i,v))
  have he : start L j b i + v.val = k.val := by
    change _ = (join h (i,v)).val + 2^L * (Fintype.equivFin S b).val
    rw [start,join_val,mul_comm i.val]
    omega
  rw [row,encode_slice_testBit,ite_eq_left v.isLt,he,encode_testBit,packed,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn,dite_eq_left k.isLt]
  exact flat_apply z b _

end SuperlinearMcsp.WordBlock.VM.Columns
