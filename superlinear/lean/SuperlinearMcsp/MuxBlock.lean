/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBalanced
import SuperlinearMcsp.ParityCost
import SuperlinearMcsp.Filler

/-!
# Alternating multiplexer levels and their signed-literal leaves
-/

noncomputable section

namespace SuperlinearMcsp.Mux

open Filler Shallow
open ParityCost (join)
open scoped Classical

variable {α : Type} {P : (α → Bool) → Prop} {q r d : ℕ}

def Literal (P : (α → Bool) → Prop) (f : α → Bool) :=
  ∃ (g : α → Bool) (b : Bool), P g ∧ ∀ x, f x = decide (g x = b)

def Inputs (P : (α → Bool) → Prop) (w : α → Bits q) :=
  ∀ i, P (fun x ↦ w x i)

theorem Literal.not {f : α → Bool} (h : Literal P f) :
    Literal P (fun x ↦ !f x) := by
  obtain ⟨g,b,hg,he⟩ := h
  refine ⟨g,!b,hg,fun x ↦ ?_⟩
  simp only [he]
  cases g x <;> cases b <;> rfl

theorem flip {f : α → Bool} (h : Ready P f d) (hd : 1 ≤ d) :
    Ready P (fun x ↦ !f x) d := by
  induction h with
  | input _ => omega
  | const _ => omega
  | gate op hf hg _ _ => exact Ready.gate (fun b c ↦ !op b c) hf hg
  | @mono f a b h _ ih =>
    by_cases ha : 1 ≤ a
    · exact (ih ha).mono (by omega)
    · exact (Ready.gate (fun u _ ↦ !u) h h).mono (by omega)

theorem Inputs.left {w : α → Bits (q+r)} (h : Inputs P w) :
    Inputs P (fun x ↦ (join q r (w x)).1) :=
  fun i ↦ h (i.castAdd r)

theorem Inputs.right {w : α → Bits (q+r)} (h : Inputs P w) :
    Inputs P (fun x ↦ (join q r (w x)).2) :=
  fun i ↦ h (Fin.natAdd q i)

theorem Inputs.pair {w : α → Bits q} {v : α → Bits r} (h : Inputs P w) (g : Inputs P v) :
    Inputs P (fun x ↦ (join q r).symm (w x,v x)) := by
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [join,Equiv.coe_fn_symm_mk,Fin.append_left]
    exact h j
  · simp only [join,Equiv.coe_fn_symm_mk,Fin.append_right]
    exact g j

theorem Inputs.test {w : α → Bits q} (h : Inputs P w) (u : Bits q)
    (hd : 1 ≤ d) (hq : q ≤ 2^d) :
    Ready P (fun x ↦ decide (w x = u)) d :=
  Ready.eq_bits _ u hd hq h

/-- At the last level the datum and its sign join the address test.
Signs are absorbed into binary gates even in the bottom layer. -/
theorem leaf {w : α → Bits q} (h : Inputs P w) (u : Bits q)
    {f : α → Bool} (hf : Literal P f) (hd : 1 ≤ d) (hn : q+1 ≤ 2^d) :
    Ready P (fun x ↦ decide (w x = u) && f x) d := by
  obtain ⟨g,b,hg,he⟩ := hf
  let e := Fin.consEquiv (fun _ : Fin (q+1) ↦ Bool)
  have hc : Inputs P (fun x ↦ e (g x,w x)) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa only [e,Fin.consEquiv_apply,Fin.cons_zero] using hg
    · simpa only [e,Fin.consEquiv_apply,Fin.cons_succ] using h j
  apply (hc.test (e (b,u)) hd hn).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [he]
  simp [and_comm]

def IsMux (P : (α → Bool) → Prop) (q : ℕ) :=
  ∀ (w : α → Bits q) (Y : Bits q → α → Bool), Inputs P w → (∀ u, Literal P (Y u)) →
    Ready P (fun x ↦ Y (w x) x) (q+4)

theorem tiny (hq : q < 16) : IsMux P q := by
  intro w Y hw hy
  have hc : Fintype.card (Bits q) ≤ 2^q := by simp [Bits]
  have h := Ready.any_of_card _ hc (fun u ↦ leaf hw u (hy u) (by decide : 1 ≤ 4) (by omega))
  apply (h.mono (by omega : 4+q ≤ q+4)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

/-- The suffix of length seven consists of blocks of lengths four and
three. It admits a preceding test on as many as 24 bits. -/
def bound (r : ℕ) := if r = 7 then 24 else r+1

inductive Tree : ℕ → Type
  | last (q : ℕ) (lo : 3 ≤ q) (hi : q < 4) : Tree q
  | step {r : ℕ} (b : ℕ) (lo : max r 4 ≤ b) (hi : b ≤ bound r) (t : Tree r) : Tree (b+r)

theorem Tree.min (t : Tree q) : 3 ≤ q := by
  induction t <;> omega

theorem Tree.exists_of_sixteen (hq : 16 ≤ q) : Nonempty (Tree q) := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h : q < 32
    · have he : Tree 7 := .step 4 (by decide) (by decide) (.last 3 (by decide) (by decide))
      have ht : Nonempty (Tree (q-7+7)) :=
        ⟨.step (q-7) (by omega) (by change q-7 ≤ 24; omega) he⟩
      rwa [Nat.sub_add_cancel (by omega)] at ht
    obtain ⟨t⟩ := ih (q/2) (by omega) (by omega)
    have h' : Nonempty (Tree (q-q/2+q/2)) :=
      ⟨.step (q-q/2) (by omega) (by unfold bound; split <;> omega) t⟩
    rwa [Nat.sub_add_cancel (by omega)] at h'

def Good : {q : ℕ} → Tree q → Bits q → Prop
  | _, .last _ _ _, w => w ≠ (fun _ ↦ false)
  | _, @Tree.step r b _ _ t, w =>
    (join b r w).1 ≠ (fun _ ↦ false) ∧ Good t (join b r w).2

end SuperlinearMcsp.Mux
