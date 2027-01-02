/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMRequest
import SuperlinearMcsp.ColumnTrace

/-!
# Resolving a relative source against a column's fixed input directory
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns.Directory

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open ScheduledRam

variable {H ℓ i w : ℕ} {u v : Expr} {D : Bits}

def digit (e : Expr) (i : ℕ) := bin .mask (bin .right e (.const i)) (.const 1)

theorem bit (h : Gives ro s u w) (ha : 0 < a) (hi : i < a) :
    Gives ro s (digit u i) (w.testBit i).toNat := by
  have hh := (h.shr (Gives.constant ro s (hi.trans Nat.lt_two_pow_self))).mask
    (Gives.constant ro s (Nat.one_lt_two_pow ha.ne'))
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow] at hh
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (w / 2^i) with he|he <;> rw [he] at hh ⊢ <;> exact hh

def field (u v : Expr) : Ref ℓ H → Expr
  | none => .const 0
  | some (.inl j) => digit u j.val
  | some (.inr j) => peek (bin .plus (.const j.val) v)

theorem field_gives {x : Word ℓ} (hD : Image.Input ro D) (hs : D.length = 2^ℓ * given H)
    (hd : D.length ≤ 2^a) (ha : 0 < a) (hl : ℓ ≤ a)
    (hu : Gives ro s u x.val) (hv : Gives ro s v (given H * x.val)) (r : Ref ℓ H) :
    Gives ro s (field u v r) (Column.query D x r).toNat := by
  rcases r with _ | (i|i)
  · exact Gives.constant ro s (Nat.two_pow_pos a)
  · change Gives ro s _ (ParityCost.asBits ℓ x i).toNat
    rw [ParityCost.asBits_at]
    exact bit hu ha (i.isLt.trans_le hl)
  · have hb : i.val + given H * x.val < D.length := by
      rw [hs,← finProdFinEquiv_apply_val (x,i)]
      exact (finProdFinEquiv (x,i)).isLt
    have hc := hb.trans_le hd
    have hg := (Gives.constant ro s (show i.val < 2 ^ a by omega)).add hv hc
    change Gives ro s _ (D.getD (finProdFinEquiv (x,i)).val false).toNat
    rw [finProdFinEquiv_apply_val]
    exact hg.input (hD _ hb) (lt_of_le_of_lt (Bool.toNat_le _) (Nat.one_lt_two_pow ha.ne'))

def sum : (n : ℕ) → (Fin n → Expr) → Expr
  | 0, _ => .const 0
  | n+1, f => bin .plus (f 0) (sum n (fun i ↦ f i.succ))

theorem sum_cost {C : ℕ} (f : Fin n → Expr) (hf : ∀ i, (f i).cost ≤ C) :
    (sum n f).cost ≤ 1 + n*(C+1) := by
  induction n with
  | zero => simp [sum,cost]
  | succ n ih =>
    rw [sum,cost,Nat.succ_mul]
    have := ih (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    have := hf 0
    omega

theorem sum_eq (f g : Fin n → Expr) (h : ∀ i, (f i).cost = (g i).cost) :
    (sum n f).cost = (sum n g).cost := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,cost,cost,h 0,ih _ _ (fun i ↦ h i.succ)]

theorem sum_gives (f : Fin n → Expr) (t : Fin n → ℕ)
    (hf : ∀ i, Gives ro s (f i) (t i)) (ht : ∑ i, t i < 2^a) :
    Gives ro s (sum n f) (∑ i, t i) := by
  induction n with
  | zero => rw [Fin.sum_univ_zero];exact Gives.constant _ _ (Nat.two_pow_pos _)
  | succ n ih =>
    rw [sum]
    rw [Fin.sum_univ_succ] at ht ⊢
    exact (hf 0).add (ih _ _ (fun i ↦ hf i.succ) (by omega)) ht

def expr (r : Fin n → Ref ℓ H) (u v m : Expr) :=
  sum n fun i ↦ bin .mask (field u v (r i)) (digit m i.val)

theorem expr_cost {C : ℕ} {m : Expr} (r : Fin n → Ref ℓ H) (hu : u.cost ≤ C)
    (hv : v.cost ≤ C) (hm : m.cost ≤ C) : (expr r u v m).cost ≤ 1+n*(2*C+10) := by
  refine sum_cost (C := 2*C+9) _ ?_
  intro i
  rcases he : r i with _ | (j|j) <;> simp only [field,digit,cost] <;> omega

theorem expr_eq {m u' v' m' : Expr} (r : Fin n → Ref ℓ H)
    (hu : u.cost = u'.cost) (hv : v.cost = v'.cost) (hm : m.cost = m'.cost) :
    (expr r u v m).cost = (expr r u' v' m').cost := by
  apply sum_eq
  intro i
  rcases he : r i with _ | (j|j) <;> simp only [field,digit,cost,hu,hv,hm]

theorem resolves {x : Source ℓ n} {m : Expr} (r : Fin n → Ref ℓ H)
    (hD : Image.Input ro D) (hs : D.length = 2^ℓ * given H)
    (hd : D.length ≤ 2^a) (hl : ℓ ≤ a) (hn : n ≤ a)
    (hu : Gives ro s u x.2.val) (hv : Gives ro s v (given H * x.2.val))
    (hm : Gives ro s m (2^x.1.val)) :
    Gives ro s (expr r u v m) (Column.read r D x).toNat := by
  let t (i : Fin n) := if i = x.1 then (Column.query D x.2 (r i)).toNat else 0
  have he : (∑ i, t i) = (Column.read r D x).toNat := by
    simp only [t,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Column.read]
  have ha := (Nat.zero_lt_of_lt x.1.isLt).trans_le hn
  rw [← he]
  refine sum_gives _ t ?_ (he ▸ (Bool.toNat_le _).trans_lt (Nat.one_lt_two_pow ha.ne'))
  intro i
  have hi := (field_gives hD hs hd ha hl hu hv (r i)).mask
    (bit hm ha (i.isLt.trans_le hn))
  rw [Nat.testBit_two_pow] at hi
  by_cases e : i = x.1
  · subst i
    simp only [decide_true,Bool.toNat_true,Nat.and_one_is_mod,
      Nat.mod_eq_of_lt (show (Column.query D x.2 (r x.1)).toNat < 2 by
        have := Bool.toNat_le (Column.query D x.2 (r x.1));omega)] at hi
    simpa only [t,ite_true] using hi
  · have hne : x.1.val ≠ i.val := fun h ↦ e (Fin.ext h.symm)
    simpa only [hne,decide_false,Bool.toNat_false,Nat.and_zero,t,ite_eq_right e] using hi

end SuperlinearMcsp.WordBlock.VM.Columns.Directory
