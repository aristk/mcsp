/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMWriteIndirect

/-!
# One complete external packet in the group loop
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Write

open Expr ProgramISA Fragment WordRead Accounting
open scoped Classical

variable {a D N M g k base frames W U i m r T : ℕ} {f : Control.Format} {w : Wiring}
    {ro s t u : Data a} {Inv : Data a → Prop} {c : CodeRows D N M}

open Rank (field)
open StreamStage (ptr buf)

variable {j n q p : ℕ} {S : Spec D N M g k base frames W a f w c ro Inv}

theorem tail_effect (S : Spec D N M g k base frames W a f w c ro Inv)
    (hc : ExprCostBound U c) (hstack : localSize a + U + 128 ≤ half a) (hg : 2^g < 2^a)
    (htotal : externalBitTotal N g f w + a ≤ 2^a) : TailStep S U := by
  intro b i rem s hs h8 h9 h11
  let q := i.val+2^g*b.val
  let p := cursor N g k base W f w q
  let bs := externalBits w f q
  let l := indirectBase W N g base + q
  have hq : q < N*2^g := Tail.row_number b i
  have hl : 16 ≤ l := (S.low.trans S.prefix_bound).trans (Nat.le_add_right _ _)
  have hlo : l < localSize a := (S.line hq).2.2
  have hbase := S.table_end.2.2.1.trans S.table_end.2.2.2.1
  obtain ⟨_,hstop,hline⟩ := group_row_memory f w c ro Inv S ⟨q,hq⟩
  change p + Timeout.blocks k bs.length ≤ base at hstop
  change l < externalBase W base at hline
  have hext : externalBase W base ≤ p := Nat.le_add_right _ _
  have hp : S.frameStart ≤ p :=
    S.prefix_bound.trans ((Nat.le_add_right _ q).trans (hline.le.trans hext))
  have hlen : bs.length + a ≤ 2^a :=
    (Nat.add_le_add_right (Tail.length_le hq) a).trans htotal
  obtain ⟨u,hinit,hu,hu8,hu9,hu11,hu13,hu14,haddr,hkeep⟩ :=
    Tail.stage S hc hstack b i rem s hs h8 h9 h11
  obtain ⟨t,hpack,ht,ht8,ht9,ht11,htape,hagree⟩ :=
    Tail.pack_advance S hc hstack hg b i rem u rfl (hstop.trans hbase) hp hlen hu hu8 hu9
      hu11 hu13 hu14
  refine ⟨t,?_,ht,ht8,ht9,?_,?_,htape,?_⟩
  · have h := hinit.prepend hpack
    rw [seq_assoc,seq_assoc _ (assignCode a (.const 14) (c.ext b)) _] at h
    exact h.mono (by omega)
  · rw [cursor_step hq]
    exact ht11
  · rw [hagree l hlo (Or.inr hl) (Or.inl (hline.trans_le hext))]
    exact haddr
  · intro j hj hr
    change j < 4 ∨ 16 ≤ j ∧ j < l ∨ externalBase W base ≤ j ∧ j < p ∨ base ≤ j at hr
    have hg' : j < 4 ∨ 16 ≤ j := by omega
    have hne : j ≠ l := by omega
    have hout : j < p ∨ p + Timeout.blocks k bs.length ≤ j := by omega
    rw [hagree j hj hg' hout,hkeep j hj hg' hne]

end SuperlinearMcsp.WordBlock.VM.Write
