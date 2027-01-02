/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMGather

/-!
# Word-level construction of a ranked offset key and product address
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Rank

open Expr ProgramISA WordRead Packet Streams Evaluator RankedLeaves
open Control (Format Group)
open scoped Classical

variable {a k i H n m : ℕ} {f : Format} {g : Group}
  {ro s : Data a} {c r z x : Expr}

structure Fits (f : Format) (H k a : ℕ) : Prop where
  header : Evaluator.Fits f H
  width : wordWidth k = a
  large : H ≤ a

theorem Fits.control (_h : Fits f H k a) : controlWidth H ≤ H/2 := Nat.sub_le _ _

theorem Fits.field (h : Fits f H k a) : f.j+f.b ≤ controlWidth H := by
  have hh := h.header.header
  have hj := h.header.coordinates
  unfold Control.Format.headerBits at hh
  omega

theorem Fits.address (h : Fits f H k a) : 2^(H/2) ≤ 2^a :=
  Nat.pow_le_pow_right (by decide) ((Nat.div_le_self _ _).trans h.large)

theorem Fits.short (h : Fits f H k a) : 2^controlWidth H ≤ 2^(H/2) :=
  Nat.pow_le_pow_right (by decide) h.control

theorem Fits.cache (h : Fits f H k a) : 2 ^ f.cacheBits ≤ 2^(H/2) := by
  have hh := h.header.header
  have hc := h.control
  unfold Control.Format.headerBits at hh
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Fits.small (h : Fits f H k a) : f.positions < 2 ^ a := by
  have hh := h.header.header
  have ht := h.header.coordinates
  have hc := h.control
  have ha := h.large
  unfold Control.Format.headerBits at hh
  exact Nat.pow_lt_pow_right (by decide) (by omega : f.j < a)

theorem Fits.pos (h : Fits f H k a) : 1 < 2 ^ a :=
  lt_of_le_of_lt (Nat.two_pow_pos _) h.small

def index (f : Format) (c r : Expr) := bin .plus r (bin .left c (.const f.j))

def pack (H : ℕ) (x z : Expr) :=
  bin .plus (bin .plus (bin .left x (.const 1)) (.const 1)) (bin .left z (.const (controlWidth H)))

theorem index_cost (f : Format) (c r : Expr) : (index f c r).cost = c.cost+r.cost+3 := by
  simp only [index,cost]
  omega

theorem pack_cost (H : ℕ) (x z : Expr) : (pack H x z).cost = x.cost + z.cost + 7 := by
  simp only [pack,cost]
  omega

theorem shifted (hn : Gives ro s x n) (hm : m < 2^a) (hv : 2^m * n < 2^a) :
    Gives ro s (.bin .left x (.const m)) (2^m * n) := by
  rw [Nat.mul_comm,← Nat.shiftLeft_eq] at hv ⊢
  exact hn.shl (Gives.constant ro s hm) hv

theorem index_ok (hf : Fits f H k a) (hg : g.Valid f)
    (hi : i < f.positions) (hc : Gives ro s c (cached f g)) (hr : Gives ro s r i) :
    Gives ro s (index f c r) (key f (cached f g) i) := by
  have h := (key_fits hf.header hg hi).trans_le (hf.short.trans hf.address)
  unfold key at h
  have hj := hf.field
  have ht := hf.control
  have ha := hf.large
  have hb : a < 2^a := Nat.lt_two_pow_self
  exact hr.add (shifted hc (by omega) (by omega)) (by omega)

theorem pack_ok (hf : Fits f H k a) (hx : Gives ro s x n) (hz : Gives ro s z m)
    (h : packed H (2*n+1) m < 2^(H/2)) :
    Gives ro s (pack H x z) (packed H (2*n+1) m) := by
  have hb := h.trans_le hf.address
  unfold packed at hb
  have ht := hf.control
  have ha := hf.large
  have hw : a < 2^a := Nat.lt_two_pow_self
  have hv := shifted hx hf.pos (by simp only [pow_one];omega)
  rw [pow_one] at hv
  exact (hv.add (Gives.constant ro s hf.pos) (by omega)).add (shifted hz (by omega) (by omega)) hb

end SuperlinearMcsp.WordBlock.VM.Rank
