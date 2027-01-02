/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassDictionary

/-!
# Reading a short interval of arbitrary signed address literals
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open scoped Classical

variable {α : Type} {P : (α → Bool) → Prop} {t v r : ℕ}

def window (j : α → ℕ) (start len : ℕ)
    (hlen : len ≤ v) (Y : Fin v → α → Bool) (x : α) : Bool :=
  if h : start ≤ j x ∧ j x < start+len then Y ⟨j x - start,by omega⟩ x else false

/-- Distinct positions of a short interval always have distinct residues,
also when the interval straddles a power-of-two boundary. -/
private theorem short_residue (start : ℕ) (h : v ≤ 2^t) :
    Function.Injective (fun i : Fin v ↦ (⟨(start+i.val)%2^t,
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^t))) := by
  intro i j he
  have hh : start+i.val ≡ start+j.val [MOD 2^t] := congrArg Fin.val he
  exact Fin.ext (((Nat.ModEq.refl start).add_left_cancel hh).eq_of_lt_of_lt
    (i.isLt.trans_le h) (j.isLt.trans_le h))

def Intervals (P : (α → Bool) → Prop) (j : α → ℕ) (t : ℕ) :=
  ∀ lo hi : ℕ, Ready P (fun x ↦ decide (lo ≤ j x ∧ j x < hi)) (t+4)

theorem window_ready (col : α → Bits r) (hc : Mux.Inputs P col)
    (htr : t ≤ r) (hi : Intervals P (fun x ↦ (Shallow.code r (col x)).val) t)
    (start len : ℕ) (hlen : len ≤ v) (hv : 0 < v) (hv' : v ≤ 2^t)
    (Y : Fin v → α → Bool) (hy : ∀ i, Mux.Literal P (Y i)) :
    Ready P (window (fun x ↦ (Shallow.code r (col x)).val) start len hlen Y) (t+5) := by
  let j := fun x ↦ (Shallow.code r (col x)).val
  let lo := fun x (i : Fin t) ↦ col x (i.castLE htr)
  let a := fun i : Fin v ↦ (⟨(start+i.val)%2^t,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^t))
  have : Nonempty (Fin v) := ⟨⟨0,hv⟩⟩
  have hinj : Function.Injective a := short_residue start hv'
  obtain ⟨read,hr⟩ := hinj.hasLeftInverse
  have hx := Mux.signed t (P := P) lo (fun u ↦ Y (read (Shallow.code t u)))
    (fun i ↦ hc (i.castLE htr)) (fun _ ↦ hy _)
  apply (((hi start (start+len)).mono (by omega)).boolAnd hx).congr
  intro x
  change (decide (start ≤ j x ∧ j x < start+len) && _) = window j start len hlen Y x
  by_cases h : start ≤ j x ∧ j x < start+len
  · let i : Fin v := ⟨j x-start,by omega⟩
    have e : Shallow.code t (lo x) = a i := by
      apply Fin.ext
      change _ = (start+(j x-start))%2^t
      rw [Nat.add_sub_of_le h.1]
      exact (code_low_mod r t htr (col x)).symm
    rw [window,dite_eq_left h,e,hr i,decide_eq_true h,Bool.true_and]
  · simp [window,h]

theorem literal_flip {f : α → Bool} (hf : Mux.Literal P f) (s : Bool) :
    Mux.Literal P (fun x ↦ f x ^^ s) := by
  cases s
  · simpa using hf
  · simpa using hf.not

end SuperlinearMcsp.RowClass
