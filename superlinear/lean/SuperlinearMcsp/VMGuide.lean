/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDirectory

/-!
# Reading an external stream by rank with three address-independent tables
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open ScheduledRam BundleIndex

variable {H ℓ r b base : ℕ}

structure Guide (I S : Type) (L n ℓ H : ℕ) where
  refs : I → Fin n → Ref ℓ H
  src : Request I S L n (List (Source ℓ n))

namespace Guide

variable [Fintype S] (h : L = g+j) (d : Guide I S L n ℓ H)

def entries (i : I) (x : Word g) (u : Column.Tape S L) :=
  d.src.table (key h d.src.plan i x u).val

def stream (i : I) (x : Word g) (u : Column.Tape S L) (D : Bits) :=
  (d.entries h i x u).map (Column.read (d.refs i) D)

def count : Request I S L n ℕ := ⟨d.src.plan, List.length ∘ d.src.table⟩

theorem count_eq (i : I) (x : Word g) (u : Column.Tape S L) (D : Bits) :
    d.count.table (key h d.count.plan i x u).val = (d.stream h i x u D).length :=
  (List.length_map _).symm

def extract (H : ℕ) : Fin 3 → Source ℓ n → ℕ
  | 0 => fun x ↦ x.2.val
  | 1 => fun x ↦ given H * x.2.val
  | 2 => fun x ↦ 2^x.1.val

def fetchTable (l : ℕ) (f : Source ℓ n → ℕ) (w : ℕ) :=
  ((d.src.table (w / 2^l))[w % 2^l]?).elim 0 f

def tables (l : ℕ) (i : Fin 3) := d.fetchTable l (extract H i)

def select (l k p base : ℕ) (i : I) :=
  peek (bin .plus (.const base) (combine l (address h k p d.src.plan i) (cell 15)))

theorem select_cost (i : I) : (d.select h l k p base i).cost ≤ 64*(n+1)+16 := by
  simp only [select,cost,combine_cost,cell]
  have := address_cost (k := k) (p := p) h d.src.plan i
  omega

def expr (l k p : ℕ) (loc : Fin 3 → ℕ) (i : I) :=
  Directory.expr (d.refs i) (d.select h l k p (loc 0) i) (d.select h l k p (loc 1) i)
    (d.select h l k p (loc 2) i)

theorem cost (i : I) (loc : Fin 3 → ℕ) :
    (d.expr h l k p loc i).cost ≤ 1+n*(2*(64*(n+1)+16)+10) :=
  Directory.expr_cost _ (d.select_cost h i) (d.select_cost h i) (d.select_cost h i)

theorem equal (i : I) (loc loc' : Fin 3 → ℕ) :
    (d.expr h l k p loc i).cost = (d.expr h l k p loc' i).cost :=
  Directory.expr_eq _ rfl rfl rfl

variable {x : Word g} {u : Column.Tape S L} {i : I} {loc : Fin 3 → ℕ} {D : Bits}
  (hs : Safe a k p g j L S) (ht : Slices.Tape s k p (packed u)) (hx : Countdown.Value s 8 x.val)
  (hb : keyWidth g j n + l ≤ b) (ha : b ≤ a) (hm : 15 < localSize a)
  (hr : Countdown.Value s 15 r) (hr' : r < 2 ^ l)

include hs ht hx hb ha hm hr hr' in
theorem select_gives (f : Source ℓ n → ℕ) (hload : Loaded ro base b (d.fetchTable l f))
    (hri : r < (d.entries h i x u).length) (hv : f (d.entries h i x u)[r] < 2 ^ a) :
    Gives ro s (d.select h l k p base i) (f (d.entries h i x u)[r]) := by
  let y : Word l := ⟨r,hr'⟩
  let w := key h d.src.plan i x u
  have he : d.fetchTable l f (pair w y).val = f (d.entries h i x u)[r] := by
    have hh := Nat.two_pow_pos l
    rw [fetchTable,pair,join_val,Nat.add_mul_div_left _ _ hh,
      Nat.div_eq_of_lt y.isLt,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y.isLt]
    change ((d.entries h i x u)[r]?).elim 0 f = _
    rw [List.getElem?_eq_getElem hri]
    rfl
  have he' : Gives ro s (cell 15) y.val := Countdown.read ro hm hr
  have hh := gives_pair (read_address h hs ht hx ro d.src.plan i (by omega)) he' (hb.trans ha)
  rw [← he] at hv ⊢
  exact hload hh ((pair w y).isLt.trans_le (Nat.pow_le_pow_right (by decide) hb)) hv

include hs ht hx hb ha hm hr hr' in
theorem gives (hload : ∀ c, Loaded ro (loc c) b (d.tables l c))
    (hD : Image.Input ro D) (hsize : D.length = 2^ℓ * given H)
    (hd : D.length ≤ 2^a) (hl : ℓ ≤ a) (hn : n ≤ a)
    (hri : r < (d.stream h i x u D).length) :
    Gives ro s (d.expr h l k p loc i) ((d.stream h i x u D)[r]).toNat := by
  have he : r < (d.entries h i x u).length := by simpa only [stream,List.length_map] using hri
  let t := (d.entries h i x u)[r]
  have hh : given H * t.2.val < 2^a := by
    by_cases hz : given H = 0
    · rw [hz,zero_mul];exact Nat.two_pow_pos _
    · have hlt := Nat.mul_lt_mul_of_pos_left t.2.isLt (Nat.pos_of_ne_zero hz)
      rw [mul_comm (given H) (2^ℓ),← hsize] at hlt
      exact hlt.trans_le hd
  simp only [stream,List.getElem_map]
  apply Directory.resolves _ hD hsize hd hl hn
  · exact select_gives h d hs ht hx hb ha hm hr hr' (extract H 0) (hload 0) he
      (t.2.isLt.trans_le (Nat.pow_le_pow_right (by decide) hl))
  · exact select_gives h d hs ht hx hb ha hm hr hr' (extract H 1) (hload 1) he hh
  · exact select_gives h d hs ht hx hb ha hm hr hr' (extract H 2) (hload 2) he
      (Nat.pow_lt_pow_right (by decide) (t.1.isLt.trans_le hn))

end Guide

end SuperlinearMcsp.WordBlock.VM.Columns
