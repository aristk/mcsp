/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMLeaf
import SuperlinearMcsp.VMCounter

/-!
# Group frames, cache words and indirection through stream pointers
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Rank

open Expr ProgramISA WordRead Packet Streams Evaluator RankedLeaves Slices
open Control (Format)
open scoped Classical

variable {a k i H n base C m j : ℕ} {f : Format} {ro s t u : Data a}
  {short : Bits} {xs : List Input} {bs : Bits}

/-- Addresses 8 and 9 are the two loop counters. -/
def Kept (s t : Data a) := ∀ j : Addr a, 10 ≤ j.val → t j = s j

theorem Kept.refl (s : Data a) : Kept s s := fun _ _ ↦ rfl
theorem Kept.trans (h : Kept s t) (h' : Kept t u) : Kept s u :=
  fun l hl ↦ (h' l hl).trans (h l hl)

theorem Kept.write (h : Kept s t) (hi : i < 10) (hs : 10 ≤ localSize a) (n : ℕ) :
    Kept s (Expr.set t i n) := by
  intro l hl
  have he : l ≠ wordOfNat (a-1) i := by
    intro he
    rw [he,word_val ((hi.trans_le hs).trans_le (localSize_le a))] at hl
    omega
  rw [Expr.set,Function.update_of_ne he,h l hl]

/-- Every word in the frame and each indirection slot lives above the two
counters and below the VM expression stack. -/
structure Cell (s : Data a) (i n : ℕ) : Prop where
  lower : 10 ≤ i
  upper : i < localSize a
  fits : n < 2 ^ a
  value : s (wordOfNat (a-1) i) = wordOfNat a n

theorem Cell.keep (h : Cell s i n) (he : Kept s t) : Cell t i n :=
  ⟨h.lower,h.upper,h.fits,(he _ (by rw [word_val (h.upper.trans_le (localSize_le a))]; exact h.lower)).trans h.value⟩

theorem Cell.read {x : Expr} (h : Cell s i n) (hx : Gives ro s x i) :
    Gives ro s (.read x) n := hx.localWord h.upper h.value h.fits

def Port (s : Data a) (k i : ℕ) (bs : Bits) : Prop :=
  ∃ l p, Cell s i l ∧ Cell s l p ∧ 10 ≤ p ∧ Tape s k p bs

theorem Port.keep (h : Port s k i bs) (he : Kept s t) : Port t k i bs := by
  obtain ⟨l,p,hl,hp,hs,hb⟩ := h
  refine ⟨l,p,hl.keep he,hp.keep he,hs,hb.fits,?_⟩
  intro j hj
  have hx : p+j < localSize a := by have := hb.fits;omega
  exact (he _ (by rw [word_val (hx.trans_le (localSize_le a))];omega)).trans (hb.data j hj)

def shift (d : ℕ) := d.log2 + 1
def field (d base n i : ℕ) := base + i + 2 ^ shift d * n

def address (d base i : ℕ) : Expr :=
  bin .plus (.const (base+i)) (bin .left (cell 8) (.const (shift d)))

def cacheExpr (d base : ℕ) := read (address d base 0)
def source (d base i : ℕ) := read (read (address d base (i+1)))

structure Frame (s : Data a) (f : Format) (k base n : ℕ) (short : Bits)
    (xs : List Input) : Prop where
  cache : Cell s (field f.d base n 0) (cached f (group short xs))
  port : ∀ j (hj : j < xs.length),
    Port s k (field f.d base n (j+1)) (stream f xs[j])

theorem Frame.keep (h : Frame s f k base n short xs) (he : Kept s t) :
    Frame t f k base n short xs :=
  ⟨h.cache.keep he,fun j hj ↦ (h.port j hj).keep he⟩

theorem addr_ok {d : ℕ} (ht : 10 ≤ localSize a) (hn : Countdown.Value s 8 n)
    (hn' : 0 < n) (hf : field d base n i < localSize a) (ro : Data a) :
    Gives ro s (address d base i) (field d base n i) := by
  have hp := hf.trans_le (localSize_le_word a)
  have he := Nat.le_mul_of_pos_right (2^shift d) hn'
  have he' : shift d < 2^shift d := Nat.lt_two_pow_self
  unfold field at hp
  exact (Gives.constant ro s (show base+i < 2^a by omega)).add
    (shifted (Countdown.read ro (by omega) hn) (by omega) (by omega)) hp

theorem Frame.cached (h : Frame s f k base n short xs) (ht : 10 ≤ localSize a)
    (hn : Countdown.Value s 8 n) (hn' : 0 < n) (ro : Data a) :
    Gives ro s (cacheExpr f.d base) (RankedLeaves.cached f (group short xs)) :=
  h.cache.read (addr_ok ht hn hn' h.cache.upper ro)

theorem Frame.sources (h : Frame s f k base n short xs) (ht : 10 ≤ localSize a)
    (hn : Countdown.Value s 8 n) (hn' : 0 < n) (ro : Data a) :
    Sources ro s f k (source f.d base) xs 0 := by
  intro j hj
  obtain ⟨l,p,hl,hp,_,hb⟩ := h.port j hj
  rw [zero_add]
  exact ⟨p,hp.read (hl.read (addr_ok ht hn hn' hl.upper ro)),hb⟩

theorem cache_cost (d base : ℕ) : (cacheExpr d base).cost = 11 := rfl
theorem source_cost (d base i : ℕ) : (source d base i).cost = 14 := rfl

end SuperlinearMcsp.WordBlock.VM.Rank
