/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMColumn
import SuperlinearMcsp.ColumnScore

/-!
# Typed subfields of a group lookup key
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open BundleIndex

def pair (x : Word n) (y : Word l) : Word (n+l) := join rfl (x,y)

theorem pair_inj {x x' : Word n} {y y' : Word l} (h : pair x y = pair x' y') :
    x = x' ∧ y = y' := Prod.mk.inj ((join (rfl : n+l=n+l)).injective h)

def combine (l : ℕ) (x y : Expr) := bin .plus y (bin .left x (.const l))

theorem combine_cost (l : ℕ) (x y : Expr) : (combine l x y).cost = x.cost + y.cost + 3 := by
  simp only [combine,cost];omega

theorem gives_pair {x : Word n} {y : Word l} {u v : Expr}
    (hx : Gives ro s u x.val) (hy : Gives ro s v y.val) (h : n+l ≤ a) :
    Gives ro s (combine l u v) (pair x y).val := by
  have he : (pair x y).val = y.val + (x.val <<< l) := by
    rw [pair,join_val,Nat.shiftLeft_eq,mul_comm x.val]
  have hb : (pair x y).val < 2 ^ a :=
    (pair x y).isLt.trans_le (Nat.pow_le_pow_right (by decide) h)
  rw [he] at hb ⊢
  have hl : l < 2^a := lt_of_le_of_lt (by omega : l ≤ a) Nat.lt_two_pow_self
  exact hy.add (hx.shl (Gives.constant ro s hl) (by omega)) hb

def pack (l : ℕ) : (n : ℕ) → (Fin n → Word l) → Word (l*n)
  | 0, _ => 0
  | n+1, f => pair (pack l n (fun i ↦ f i.succ)) (f 0)

def packExpr (l : ℕ) : (n : ℕ) → (Fin n → Expr) → Expr
  | 0, _ => .const 0
  | n+1, f => combine l (packExpr l n (fun i ↦ f i.succ)) (f 0)

theorem pack_inj (l n : ℕ) : Function.Injective (pack l n) := by
  induction n with
  | zero => intro f g _;exact funext fun i ↦ Fin.elim0 i
  | succ n ih =>
    intro f g he
    rw [pack,pack] at he
    obtain ⟨h₁,h₂⟩ := pair_inj he
    exact funext fun i ↦ Fin.cases h₂ (fun j ↦ congrFun (ih h₁) j) i

theorem pack_cost (f : Fin n → Expr) (hf : ∀ i, (f i).cost ≤ M) :
    (packExpr l n f).cost ≤ 1 + n*(M+3) := by
  induction n with
  | zero => simp [packExpr,cost]
  | succ n ih =>
    rw [packExpr,combine_cost,Nat.succ_mul]
    have := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have := hf 0
    omega

theorem gives_pack (x : Fin n → Word l) (f : Fin n → Expr)
    (h : l*n ≤ a) (hf : ∀ i, Gives ro s (f i) (x i).val) :
    Gives ro s (packExpr l n f) (pack l n x).val := by
  induction n with
  | zero => exact Gives.constant _ _ (Nat.two_pow_pos a)
  | succ n ih =>
    rw [packExpr,pack]
    rw [Nat.mul_succ] at h
    exact gives_pair (ih _ _ (by omega) (fun i ↦ hf i.succ)) (hf 0) h

variable [Fintype S] (h : L = g+j)

def low (h : L = g+j) (q : Query S L) : Word j :=
  match q with
  | none => 0
  | some (_,u) => ((join h).symm u).2

def values (z : Column.Tape S L) (x : Word g) (q : Query S L) : Word (2^j) :=
  match q with
  | none => 0
  | some (b,u) =>
    let i := ShiftLeg.xor x ((join h).symm u).1
    ⟨row j z b i, (Packet.encode_lt _).trans_le
      (Nat.pow_le_pow_right (by decide) (List.length_take_le _ _))⟩

def take (z : Column.Tape S L) (x : Word g) (q : Query S L) :=
  pair (values h z x q) (low h q)

theorem values_bit (z : Column.Tape S L) (x : Word g) (i : Word j) (q : Query S L) :
    (values h z x q).val.testBit (ShiftLeg.xor i (low h q)).val =
      Column.sample z (join h (x,i)) q := by
  rcases q with _ | ⟨b,u⟩
  · exact Nat.zero_testBit _
  simp only [values,low,Column.sample,row_bit h]
  rw [← split_shift h,Equiv.apply_symm_apply]

def keyWidth (g j n : ℕ) := g + (n + (2^j + j)*n)

def key (P : Plan I S L n) (i : I) (x : Word g) (z : Column.Tape S L) :
    Word (keyWidth g j n) :=
  pair x (pair (P.tag i) (pack _ n (fun k ↦ take h z x (P.src i k))))

theorem key_eq {P : Plan I S L n} {i i' : I} {x x' : Word g} {u v : Column.Tape S L}
    (he : key h P i x u = key h P i' x' v) :
    x = x' ∧ ∀ l : Word j, P.equal i i' (join h (x,l)) u v := by
  obtain ⟨rfl,he⟩ := pair_inj he
  obtain ⟨htag,hdata⟩ := pair_inj he
  refine ⟨rfl,fun l ↦ ⟨htag,fun k ↦ ?_⟩⟩
  obtain ⟨hv,hl⟩ := pair_inj (congrFun (pack_inj _ _ hdata) k)
  rw [← values_bit,← values_bit,hv,hl]

end SuperlinearMcsp.WordBlock.VM.Columns
