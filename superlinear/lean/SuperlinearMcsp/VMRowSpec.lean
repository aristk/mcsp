/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRowStorage

/-!
# Instantiating the frame writer with compiled column expressions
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

variable {H₀ C c : ℕ} {loc : Slot → ℕ}

def make (h : L = g+j) (R : Design V E S L d j n ℓ H)
    (k p l base : ℕ) (loc : Slot → ℕ) :
    Write.CodeRows (d+1) (Fintype.card V) (Fintype.card E) where
  cache v := R.header.expr h k p (loc (.inl 0)) (ordinal V v)
  ptr v i := indirect R.graph h base (ordinal V v) i
  len e := R.lengths.expr h k p (loc (.inl 1)) (ordinal E e)
  ext v := R.direct.count.expr h k p (loc (.inl 2)) (ordinal V v)
  bit v := R.direct.expr h l k p (loc ∘ Sum.inr) (ordinal V v)

theorem made_cost {h : L = g+j} (R : Design V E S L d j n ℓ H) {b : ℕ}
    (hn : 256 ≤ n) (hd : d ≤ n) (hj : j ≤ n) :
    Write.ExprCostBound (n^4) (make h R k p l b loc) := by
  have he : n ≤ n^4 := Nat.le_self_pow (by decide : 4 ≠ 0) _
  constructor
  · intro v
    exact (Request.expr_cost _ _ _).trans (address_bound hn (span_bound hn hd hj))
  · intro v i
    exact (indirect_cost _ _ _ _).trans (by omega)
  · intro e
    exact (Request.expr_cost _ _ _).trans (score_bound hn)
  · intro v
    exact (Request.expr_cost _ _ _).trans (score_bound hn)
  · intro v
    exact (Guide.cost _ _ _ _).trans (bit_bound hn)

open LaterScale PrimeScale VerifierSize LayoutFit

theorem limit (b : Room H₀ H) (hd : 1 ≤ d) (hu : d ≤ U H) :
    base H₀ H d ≤ Q H₀ H * 2^H := by
  have := base_upper b hd hu
  have := b.time
  omega

theorem stop (b : Settings H₀ H d c C) (hw : Size H₀ H d c w)
    (hd : 1 ≤ d) (hu : d ≤ U H) :
    StreamStage.stop (base H₀ H d) (wordIndex H) w (format H d) ≤ localSize (wordSize H) := by
  have ht := (b.stream w hw).time
  unfold StreamStage.cost instructionLimit at ht
  have hh := b.size.memory
  have hb := limit b.size hd hu
  have hh' : base H₀ H d ≤ 32*(groups H₀ H * U H) := base_upper b.size hd hu
  have := b.size.time
  unfold StreamStage.stop StreamStage.buf StreamStage.ptr
  omega

theorem spec (hn : (d+1) ≤ U H) (b : Settings H₀ H (d+1) c C)
    (hw : Size H₀ H (d+1) c w)
    {R : Design V E S L d (LaterScale.j H) n ℓ H} {h : L = g+LaterScale.j H}
    {ro : Data (wordSize H)}
    (hr : Access (f := format H (d+1)) h R u D w (wordSize H) (wordIndex H)
      Choices.origin loc ro)
    (hu : Fintype.card S * 2^L ≤ P H₀ H) :
    Nonempty (Write.Spec (d+1) (Fintype.card V) (Fintype.card E) g (wordIndex H)
      (base H₀ H (d+1)) (frames H₀ H) (capacity H₀ H) (wordSize H) (format H (d+1))
      w (make h R (wordIndex H) Choices.origin (LaterScale.j H+(H.log2+1)) (base H₀ H (d+1)) loc)
      ro (fun s ↦ Slices.Tape s (wordIndex H) Choices.origin (packed u))) := by
  have hh := hr.exactRow
  have hgr := Design.Exact.groups (f := format H (d+1)) hh
  have hsh := Design.Exact.shared (f := format H (d+1)) hh
  have hex := Design.Exact.external (f := format H (d+1)) hh
  have hg := hgr.ge.trans hw.count
  have he := (external_le (wordIndex H) hex (f := format H (d+1))).trans
    (hw.external.trans b.size.copy)
  have hc : 16+Timeout.blocks (wordIndex H) (packed u).length ≤ frames H₀ H := by
    rw [packed_len]
    exact Nat.add_le_add_left (Choices.packed (by have := b.size.large;omega) hu) _
  have hs := stop b hw (Nat.succ_pos d) hn
  have hp : base H₀ H (d+1)+w.shared.length+w.shared.length ≤ 2^wordSize H := by
    apply le_trans _ (localSize_le_word _)
    unfold StreamStage.stop StreamStage.buf StreamStage.ptr at hs
    omega
  exact ⟨⟨frames H₀ H,fun ⦃_ _⦄ ht he ↦ preserve ht hc he,hw.shape,hgr,hsh,hex,
    Nat.succ_pos d,
    fun _ hq ↦ (Design.Exact.ends (f := format H (d+1)) hh) hq,
    fun _ hq ↦ (Design.Exact.first (f := format H (d+1)) hh) hq _,
    portIndex R.graph h,
    fun _ hq i ↦ (Design.Exact.next (f := format H (d+1)) hh) hq i _,
    fun _ hq i ↦ (port_bound R.graph h hq i).trans_eq hsh.symm,
    rfl,Nat.le_add_right _ _,le_rfl,(Nat.le_add_right _ _).trans (gap hg),
    base_low,Q H₀ H * 2^H,limit b.size (Nat.succ_pos d) hn,field_bound hg,
    hs,he,fun v i ↦ (number_bound i v).trans_eq hsh.symm,
    fun v _ _ ht hx ↦ (Access.header (f := format H (d+1)) hr) ht hx v,
    fun v _ i _ _ hx ↦ (Access.pointer (f := format H (d+1)) hr) hx v i hp,
    fun v i _ ht hx ↦ (Access.length (f := format H (d+1)) hr) ht hx v ((number_bound i v).trans_eq hsh.symm),
    fun v _ _ ht hx ↦ (Access.countBits (f := format H (d+1)) hr) ht hx v,
    fun v _ _ _ ht hx ↦ (Access.bit (f := format H (d+1)) hr) ht hx v⟩⟩

end SuperlinearMcsp.WordBlock.VM.Columns
