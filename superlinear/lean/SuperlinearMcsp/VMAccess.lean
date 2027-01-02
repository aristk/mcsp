/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDesignBounds

/-!
# Simultaneous evaluation of every field and external bit of a row
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead Router Column RegularNetwork GraphPackets BundleIndex
open scoped Classical

variable {a k g j L M n p l d ℓ H : ℕ} {S T V E X : Type}
  {ro s : Data a} {z : T → Column.Tape S L} {ok : T → Prop} {f : Control.Format}

open Accounting

variable [Fintype V] [Fintype E] [Fintype S] {h : L = g+f.j}
  {R : Design V E S L d f.j n ℓ H} {u : Column.Tape S L} {D : Bits} {w : Wiring} {q : ℕ}

structure Access (h : L = g+f.j) (R : Design V E S L d f.j n ℓ H)
    (u : Column.Tape S L) (D : Bits) (w : Wiring)
    (a k p : ℕ) (loc : Slot → ℕ) (ro : Data a) : Prop where
  exactRow : R.Exact h f u D w
  safe : Safe a k p g f.j L S
  fits : Rank.Fits f H k a
  ready : Forest.Ready w f H
  mainKey : keyWidth g f.j (span d f.j n) ≤ H/2
  bitKey : keyWidth g f.j n + (f.j+f.b) ≤ H/2
  large : 15 < localSize a
  index : ℓ ≤ a
  count : n ≤ a
  lengths : ∀ i (hi : i < w.shared.length), packetStreamLength f.positions w.shared[i] < 2 ^ a
  tables : ∀ i, Loaded ro (loc i) (H/2) (R.tables (f.j+f.b) i)
  input : Image.Input ro D
  size : D.length = 2^ℓ * ScheduledRam.given H
  bound : D.length ≤ 2^a

namespace Access

variable {loc : Slot → ℕ} (b : Access h R u D w a k p loc ro)
    {x : Word g} (ht : Slices.Tape s k p (packed u)) (hx : Countdown.Value s 8 x.val)

include b in
theorem capacity : H / 2 ≤ a := (Nat.div_le_self _ _).trans b.fits.large

include b ht hx

theorem header (v : Fin (Fintype.card V)) :
    Gives ro s (R.header.expr h k p (loc (.inl 0)) (ordinal V v))
      (cacheWord f w (x.val + 2^g*v.val)) := by
  refine R.header.gives h b.safe ht hx b.mainKey b.capacity (b.tables (.inl 0))
    ?_ (b.exactRow.cache_lt b.ready b.fits (number_bound x v))
  rw [← number_at]
  exact b.exactRow.header _ _

omit ht in
theorem pointer {base : ℕ} (v : Fin (Fintype.card V)) (i : Fin d)
    (hb : base + w.shared.length + w.shared.length ≤ 2^a) :
    Gives ro s (indirect R.graph h base (ordinal V v) i)
      (StreamStage.ptr base w + portIndex R.graph h (x.val + 2^g*v.val) i) := by
  rw [StreamStage.ptr,b.exactRow.shared,← number_at]
  rw [b.exactRow.shared] at hb
  exact indirect_value R.graph h _ i hx b.safe.large b.safe.index hb

theorem length (e : Fin (Fintype.card E)) (hi : x.val + 2^g*e.val < w.shared.length) :
    Gives ro s (R.lengths.expr h k p (loc (.inl 1)) (ordinal E e))
      (packetStreamLength f.positions w.shared[x.val + 2^g*e.val]) := by
  refine R.lengths.gives h b.safe ht hx (le_trans (Nat.le_add_right _ _) b.bitKey)
    b.capacity (b.tables (.inl 1)) ?_ (b.lengths _ hi)
  simpa only [number_at,Control.Format.positions] using b.exactRow.lengths (ordinal E e) x (by rwa [number_at])

theorem countBits (v : Fin (Fintype.card V)) :
    Gives ro s (R.direct.count.expr h k p (loc (.inl 2)) (ordinal V v))
      (outside w f.j (x.val + 2^g*v.val)).length := by
  have hh := b.exactRow.outside_lt b.ready (number_bound x v)
  have hl := b.bitKey
  have ha := b.capacity
  refine R.direct.count.gives h b.safe ht hx (le_trans (Nat.le_add_right _ _) b.bitKey)
    ha (b.tables (.inl 2)) ?_ (hh.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [Guide.count_eq _ _ _ _ _ D,b.exactRow.direct,number_at]

theorem bit {r : ℕ} (v : Fin (Fintype.card V))
    (hr : r < (outside w f.j (x.val + 2^g*v.val)).length) (hv : Countdown.Value s 15 r) :
    Gives ro s (R.direct.expr h (f.j+f.b) k p (loc ∘ Sum.inr) (ordinal V v))
      ((outside w f.j (x.val + 2^g*v.val))[r]).toNat := by
  have he := b.exactRow.direct (ordinal V v) x
  rw [number_at] at he
  have hb := hr.trans (b.exactRow.outside_lt b.ready (number_bound x v))
  have hg := Guide.gives h R.direct (i := ordinal V v) (loc := loc ∘ Sum.inr)
    b.safe ht hx b.bitKey b.capacity b.large hv hb (fun c ↦ b.tables (.inr c))
    b.input b.size b.bound b.index b.count (by rwa [he])
  simpa only [he] using hg

end Access

end SuperlinearMcsp.WordBlock.VM.Columns
