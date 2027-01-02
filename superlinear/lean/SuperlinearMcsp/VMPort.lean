/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRowOrder

/-!
# Shared pointer expressions use only a block offset and a high XOR mask
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead Router Column RegularNetwork GraphPackets BundleIndex
open scoped Classical

variable {a k g j L M n p l d ℓ H : ℕ} {S T V E X : Type}
  {ro s : Data a} {z : T → Column.Tape S L} {ok : T → Prop} {f : Control.Format}

variable [Fintype V] [Fintype E] {base : ℕ} (G : Shape V E L d) (h : L = g+j)

def indirect (base : ℕ) (v : V) (i : Fin d) : Expr :=
  let r := source G h (0,v) i
  bin .plus (bin .xor (cell 8) (.const r.1.val))
    (.const ((base + Fintype.card E*2^g) + 2^g * (Fintype.equivFin E r.2).val))

omit [Fintype V] in
theorem indirect_cost (v : V) (i : Fin d) : (indirect G h base v i).cost ≤ 10 := by
  simp only [indirect,cell,cost]
  decide

theorem indirect_value {x : Word g} (v : V) (i : Fin d)
    (hx : Countdown.Value s 8 x.val) (hs : 8 < localSize a) (hg : g ≤ a)
    (hb : base + Fintype.card E * 2^g + Fintype.card E * 2^g ≤ 2^a) :
    Gives ro s (indirect G h base v i)
      (base + Fintype.card E * 2^g + portIndex G h (number (x,v)) i) := by
  let r := source G h (0,v) i
  have hc : number (x,v) < Fintype.card V * 2^g := by
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_comm] using number_lt (x,v)
  have he : portIndex G h (number (x,v)) i = (x.val ^^^ r.1.val) +
      2^g * (Fintype.equivFin E r.2).val := by
    rw [port_number,source_translation]
    change number (Column.step x r) = _
    rw [Column.step,pad_same,Shape.translate,number_pair]
    rfl
  have ht := port_bound G h hc i
  rw [he] at ht ⊢
  rw [show base + Fintype.card E * 2^g + ((x.val ^^^ r.1.val) + 2^g * (Fintype.equivFin E r.2).val) =
      (x.val ^^^ r.1.val) + ((base + Fintype.card E * 2^g) +
        2^g * (Fintype.equivFin E r.2).val) by omega]
  exact ((Countdown.read ro hs hx).exclusive (Gives.constant ro s
    (r.1.isLt.trans_le (Nat.pow_le_pow_right (by decide) hg)))).add
      (Gives.constant ro s (show base + Fintype.card E*2^g +
        2^g*(Fintype.equivFin E r.2).val < 2^a by omega)) (by omega)

end SuperlinearMcsp.WordBlock.VM.Columns
