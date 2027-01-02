/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMDirectKey

/-!
# Building the column key in the expression machine
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open BundleIndex

variable [Fintype S] (h : L = g+j)

def fromRow (k p : ℕ) (b : S) (d : Word g) (j L : ℕ) : Expr :=
  let x := bin .xor (cell 8) (.const d.val)
  let r := bin .plus (.const (2^L * (Fintype.equivFin S b).val)) (bin .left x (.const j))
  chunk k p (2^j) r

def fetch (h : L = g+j) (k p : ℕ) (q : Query S L) : Expr :=
  let values := match q with
    | none => .const 0
    | some (b,u) => fromRow k p b ((join h).symm u).1 j L
  combine j values (.const (low h q).val)

def address (h : L = g+j) (k p : ℕ) (P : Plan I S L n) (i : I) : Expr :=
  combine (n+(2^j+j)*n) (cell 8) (combine ((2^j+j)*n) (.const (P.tag i).val)
    (packExpr (2^j + j) n (fun r ↦ fetch h k p (P.src i r))))

theorem fetch_cost (k p : ℕ) (q : Query S L) : (fetch h k p q).cost ≤ 40 := by
  rcases q with _ | ⟨b,w⟩ <;> simp only [fetch,fromRow,combine_cost,chunk,cell,cost] <;> decide

theorem address_cost (P : Plan I S L n) (i : I) :
    (address h k p P i).cost ≤ 64*(n+1) := by
  rw [address,combine_cost,combine_cost]
  have hw := pack_cost (l := 2^j+j) (fun r ↦ fetch h k p (P.src i r))
    (fun r ↦ fetch_cost h k p _)
  simp only [cell,cost];omega

structure Safe (a k p g j L : ℕ) (S : Type) [Fintype S] : Prop where
  width : wordWidth k = a
  digit : j ≤ k
  index : g ≤ a
  tape : Fintype.card S * 2^L ≤ 2^a
  large : 8 < localSize a

variable {x : Word g} {z : Column.Tape S L}
    (hs : Safe a k p g j L S) (ht : Slices.Tape s k p (packed z)) (hx : Countdown.Value s 8 x.val)

theorem packed_len (z : Column.Tape S L) : (packed z).length = Fintype.card S * 2^L :=
  List.length_ofFn

include hs ht hx h in
theorem read_row (ro : Data a) (b : S) (d : Word g) :
    Gives ro s (fromRow k p b d j L) (row j z b (ShiftLeg.xor x d)) := by
  let i := ShiftLeg.xor x d
  have hv := (Countdown.read ro hs.large hx).exclusive (Gives.constant ro s
    (d.isLt.trans_le (Nat.pow_le_pow_right (by decide) hs.index)))
  have hb : start L j b i < 2 ^ a :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos j)) ((start_le h b i).trans hs.tape)
  rw [start,← Nat.shiftLeft_eq] at hb
  have hj : j < 2 ^ a := lt_trans (hs.digit.trans_lt
    (show k < a from hs.width ▸ Nat.lt_two_pow_self)) Nat.lt_two_pow_self
  have hi := hv.shl (Gives.constant ro s hj) (show i.val <<< j < 2^a by omega)
  have he := (Gives.constant ro s (lt_of_le_of_lt (Nat.le_add_right _ _) hb)).add hi hb
  have eq : i.val <<< j = i.val * 2^j := Nat.shiftLeft_eq _ _
  change Gives ro s _ (_ + (i.val <<< j)) at he
  rw [eq] at he
  exact chunk_reads ht hs.width he ((start_le h b i).trans_eq (packed_len z).symm)
    (pow_dvd_pow _ hs.digit) (start_dvd h b i) (Nat.two_pow_pos _)

include hs ht hx in
theorem read_fetch (ro : Data a) (q : Query S L) (hh : 2^j+j ≤ a) :
    Gives ro s (fetch h k p q) (take h z x q).val := by
  unfold take fetch
  refine gives_pair ?_ (Gives.constant ro s
    ((low h q).isLt.trans_le (Nat.pow_le_pow_right (by decide) ((Nat.le_add_left _ _).trans hh)))) hh
  rcases q with _ | ⟨b,u⟩
  · exact Gives.constant _ _ (Nat.two_pow_pos a)
  · exact read_row h hs ht hx ro b _

include hs ht hx in
theorem read_address (ro : Data a) (P : Plan I S L n) (i : I)
    (hn : keyWidth g j n ≤ a) :
    Gives ro s (address h k p P i) (key h P i x z).val := by
  unfold keyWidth at hn
  refine gives_pair (Countdown.read ro hs.large hx)
    (gives_pair (Gives.constant ro s
      ((P.tag i).isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))) ?_ (by omega)) hn
  refine gives_pack _ _ (by omega) ?_
  intro r
  exact read_fetch h hs ht hx ro _ ((Nat.le_mul_of_pos_right (2^j+j)
    (Nat.zero_lt_of_lt r.isLt)).trans (by omega))

end SuperlinearMcsp.WordBlock.VM.Columns
