/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MuxBlock

/-!
# The alternating tree on addresses with no zero block
-/

noncomputable section

namespace SuperlinearMcsp.Mux

open Filler Shallow
open ParityCost (join)
open scoped Classical

variable {α : Type} {P : (α → Bool) → Prop} {q r d : ℕ}

/-- The next level has room for a signal arriving this late. -/
def cap : {q : ℕ} → Tree q → ℕ
  | _, .last _ _ _ => 2
  | _, @Tree.step r _ _ _ _ => r+2

theorem cap_pos (t : Tree q) : 1 ≤ cap t := by
  cases t <;> simp [cap]

theorem cap_fits (t : Tree q) : bound q ≤ 2^(cap t) := by
  cases t with
  | last _ _ hi => simp only [cap,bound]; split <;> omega
  | @step r b _ hi t =>
    have := t.min
    have hh := Nat.lt_two_pow_self (n := r)
    have h5 := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ r+2)
    change b ≤ if r = 7 then 24 else r+1 at hi
    simp only [cap,bound]
    rw [pow_add] at h5 ⊢
    split at hi <;> split <;> omega

/-- At each OR reserve the slot of the zero pattern for a test.
For the other patterns the computation may be partial off the promise. -/
private theorem reserve (w : α → Bits q) (Y e : α → Bool)
    (Q : α → Prop) (he : Ready P e d)
    (h : ∀ u : Bits q, ∃ f, Ready P f d ∧
      ∀ x, Q x → f x = (decide (w x = u) && Y x)) :
    ∃ f, Ready P f (q+d) ∧ ∀ x, w x ≠ (fun _ ↦ false) → Q x → f x = (e x || Y x) := by
  choose F hF hs using h
  let z : Bits q := fun _ ↦ false
  let G := fun u ↦ if u = z then e else F u
  have hg (u) : Ready P (G u) d := by
    unfold G
    split
    · exact he
    · exact hF _
  have hor := Ready.any_of_card G (by simp [Bits] : Fintype.card (Bits q) ≤ 2^q) hg
  refine ⟨_,hor.mono (Nat.add_comm ..).le,?_⟩
  intro x hn hx
  change w x ≠ z at hn
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨u,hu⟩
    by_cases hz : u = z
    · exact Or.inl (by simpa [G,hz] using hu)
    · apply Or.inr
      simp [G,hz,hs u x hx] at hu
      exact hu.2
  · rintro (ha|hb)
    · exact ⟨z,by simp [G,ha]⟩
    · exact ⟨w x,by simp [G,hn,hs _ _ hx,hb]⟩

/-- Negating one OR expansion gives the dual AND expansion without
spending another level. -/
theorem core (t : Tree q) (w : α → Bits q) (Y : Bits q → α → Bool)
    (hw : Inputs P w) (hy : ∀ u, Literal P (Y u))
    (e : α → Bool) (he : Ready P e (cap t)) :
    ∃ f, Ready P f (q+2) ∧ ∀ x, Good t (w x) → f x = (e x || Y (w x) x) := by
  induction t generalizing e with
  | last q _ hi =>
    have hu (u : Bits q) : ∃ f, Ready P f 2 ∧
        ∀ x, True → f x = (decide (w x = u) && Y (w x) x) := by
      refine ⟨_,leaf hw u (hy u) (by decide : 1 ≤ 2) (by omega),fun x _ ↦ ?_⟩
      by_cases h : w x = u <;> simp [h]
    obtain ⟨f,hf,hr⟩ := reserve w _ e (fun _ ↦ True) he hu
    exact ⟨f,hf,fun x h ↦ hr _ h trivial⟩
  | @step r b lo hi t ih =>
    let a := fun x ↦ (join b r (w x)).1
    let l := fun x ↦ (join b r (w x)).2
    have hu (u : Bits b) : ∃ f, Ready P f (r+2) ∧
        ∀ x, Good t (l x) → f x = (decide (a x = u) && Y (w x) x) := by
      have hh := flip (hw.left.test u (cap_pos t) (hi.trans (cap_fits t))) (cap_pos t)
      obtain ⟨f,hf,hr⟩ := ih l (fun v x ↦ !Y ((join b r).symm (u,v)) x)
        hw.right (fun v ↦ (hy _).not) _ hh
      refine ⟨_,flip hf (by omega),fun x hx ↦ ?_⟩
      have hw' : (join b r).symm (a x,l x) = w x := (join b r).symm_apply_apply _
      change (!f x) = _
      rw [hr x hx,Bool.not_or,Bool.not_not,Bool.not_not]
      change (decide (a x = u) && _) = _
      by_cases hu : a x = u
      · rw [← hu,hw']
      · simp [hu]
    obtain ⟨f,hf,hr⟩ := reserve a _ e _ he hu
    refine ⟨f,hf.mono (by simp [cap,Nat.add_assoc]),fun x h ↦ ?_⟩
    rw [Good] at h
    exact hr x h.1 h.2

end SuperlinearMcsp.Mux
