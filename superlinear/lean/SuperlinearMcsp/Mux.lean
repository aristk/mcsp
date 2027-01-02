/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MuxCore

/-!
# Exact selection in depth q+4 by restoring zero blocks
-/

noncomputable section

namespace SuperlinearMcsp.Mux

open Filler Shallow
open ParityCost (join)
open scoped Classical

variable {α : Type} {P : (α → Bool) → Prop} {q r b k : ℕ}

private theorem good_ready (t : Tree q) (w : α → Bits q) (h : Inputs P w) :
    Ready P (fun x ↦ decide (Good t (w x))) q := by
  induction t with
  | last q lo hi =>
    have hh := flip (h.test (fun _ ↦ false) (by omega : 1 ≤ q)
      (Nat.lt_two_pow_self.le)) (by omega)
    apply hh.congr
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Good]
  | @step r b lo hi t ih =>
    have hmin := t.min
    have hh := flip (h.left.test (fun _ ↦ false) (by omega : 1 ≤ b)
      Nat.lt_two_pow_self.le) (by omega)
    have hl := (ih _ h.right).mono (by omega : r ≤ b)
    apply ((hh.boolAnd hl).mono (by omega : b+1 ≤ b+r)).congr
    intro x
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp [Good]

/-- An exceptional term fixes a zero block, and recursively multiplexes
the remaining data using every other bit of the address. -/
private theorem exception_term (hb : b ≤ 2^(r+4)) (ih : IsMux P r)
    (a : α → Bits b) (w : α → Bits r)
    (ha : Inputs P a) (hw : Inputs P w)
    (Y : Bits r → α → Bool) (hy : ∀ u, Literal P (Y u)) :
    Ready P (fun x ↦ decide (a x = fun _ ↦ false) && Y (w x) x) (r+5) :=
  (ha.test _ (by omega) hb).boolAnd (ih w Y hw hy)

/-- Before processing a block, the earlier terms have already been ORed.
The accumulator has an extra level of slack for the two final blocks. -/
private def credit : {q : ℕ} → Tree q → ℕ
  | _, .last _ _ _ => 5
  | _, @Tree.step r _ _ _ _ => r+5

private theorem next_credit (t : Tree r) (h : max r 4 ≤ b) :
    r+6 ≤ b + credit t := by
  cases t with
  | last => simp only [credit]; omega
  | step _ _ _ t =>
    have := t.min
    simp only [credit]
    omega

private theorem exceptions (t : Tree q)
    (ih : ∀ j < q+k, IsMux P j)
    (w : α → Bits q) (v : α → Bits k) (hw : Inputs P w) (hv : Inputs P v)
    (Y : Bits q → Bits k → α → Bool) (hy : ∀ u l, Literal P (Y u l))
    (acc : α → Bool) (hac : Ready P acc (k+credit t)) :
    Ready P (fun x ↦ acc x || (!decide (Good t (w x)) && Y (w x) (v x) x)) (q+k+3) := by
  induction t generalizing k acc with
  | last b lo hi =>
    have hb : b ≤ 2^(k+4) := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 4 ≤ k+4)
      omega
    let z : Bits b := fun _ ↦ false
    have he := exception_term hb (ih k (by omega)) w v hw hv (Y z) (hy z)
    simp only [credit] at hac
    apply ((hac.boolOr (he.mono (by omega))).mono (by omega : k+5+1 ≤ b+k+3)).congr
    intro x
    have hdec : decide (Good (.last b lo hi) (w x)) = decide (w x ≠ z) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rfl
    rw [hdec]
    change (acc x || (decide (w x = z) && _)) = (acc x || (!decide (w x ≠ z) && _))
    by_cases hz : w x = z <;> simp [hz]
  | @step r b lo hi t rec =>
    have hr := t.min
    let a := fun x ↦ (join b r (w x)).1
    let l := fun x ↦ (join b r (w x)).2
    let z : Bits b := fun _ ↦ false
    let Z := fun u ↦ Y ((join b r).symm (z,(join r k u).1)) (join r k u).2
    have hb : b ≤ 2^(r+k+4) := by
      have hh := Nat.lt_two_pow_self (n := r+k+4)
      have h' := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ r+k+4)
      change b ≤ if r = 7 then 24 else r+1 at hi
      split at hi <;> omega
    have he := exception_term hb (ih (r+k) (by omega)) a _ hw.left
      (hw.right.pair hv) Z (fun u ↦ hy _ _)
    let acc' := fun x ↦ acc x || (decide (a x = z) &&
      Y ((join b r).symm (z,l x)) (v x) x)
    have ha : Ready P acc' (b+k+credit t) := by
      simp only [credit] at hac
      have hc := next_credit t lo
      apply ((hac.boolOr (he.mono (by omega))).mono
        (by omega : k+(r+5)+1 ≤ b+k+credit t)).congr
      intro x
      simp only [acc',Z,Equiv.apply_symm_apply]
      rfl
    let Y' := fun u e ↦ Y ((join b r).symm ((join b k e).1,u)) (join b k e).2
    have htail := rec (k := b+k) (fun j hj ↦ ih j (by omega))
      l _ hw.right (hw.left.pair hv) Y' (fun u e ↦ hy _ _) acc' ha
    apply (htail.mono (by omega : r+(b+k)+3 ≤ b+r+k+3)).congr
    intro x
    have hw' : (join b r).symm (a x,l x) = w x := (join b r).symm_apply_apply _
    have hdec : decide (Good (.step b lo hi t) (w x)) = decide (a x ≠ z ∧ Good t (l x)) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rfl
    rw [hdec]
    simp only [Y',Equiv.apply_symm_apply,acc']
    change (acc x || (decide (a x = z) && _) ||
      (!decide (Good t (l x)) && Y ((join b r).symm (a x,l x)) (v x) x)) =
      (acc x || (!decide (a x ≠ z ∧ Good t (l x)) && _))
    rw [hw']
    by_cases hz : a x = z
    · have h' : (join b r).symm (z,l x) = w x := by rw [← hz,hw']
      simp only [h',hz,ne_eq,not_true_eq_false,false_and,decide_true,decide_false]
      cases acc x <;> cases Y (w x) (v x) x <;> simp
    · simp [hz]

theorem signed (q : ℕ) : IsMux P q := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h : q < 16
    · exact tiny h
    obtain ⟨t⟩ := Tree.exists_of_sixteen (q := q) (by omega)
    intro w Y hw hy
    obtain ⟨f,hf,he⟩ := core t w Y hw hy (fun _ ↦ false) ((Ready.const false).mono (by omega))
    have hg := hf.boolAnd ((good_ready t w hw).mono (by omega))
    have hx := exceptions (k := 0) t ih w (fun _ _ ↦ false) hw (fun i ↦ Fin.elim0 i)
      (fun a _ ↦ Y a) (fun a _ ↦ hy a) (fun _ ↦ false) ((Ready.const false).mono (by omega))
    apply (hg.boolOr hx).congr
    intro x
    by_cases hgood : Good t (w x)
    · simp [he x hgood,hgood]
    · simp [hgood]

end SuperlinearMcsp.Mux
