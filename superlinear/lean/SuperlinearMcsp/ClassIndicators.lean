/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ClassDictionary

/-!
# Balanced indicators of the corrected and unchanged parts of a row
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open ParityCost (join)
open scoped Classical

variable {α : Type} {P Q : (α → Bool) → Prop} {d b r n R c : ℕ}

private theorem substitute {f : α → Bool} (h : Ready Q f d)
    (hg : ∀ g, Q g → Ready P g r) : Ready P f (r+d) := by
  induction h with
  | input hh => exact hg _ hh
  | const _ => exact (Ready.const _).mono (by omega)
  | gate op _ _ ih ih' => exact Ready.gate op ih ih'
  | mono _ _ ih => exact ih.mono (by omega)

/-- On d inputs a disjunctive normal form has depth at most 2d. -/
private theorem short (hd : 1 ≤ d) (v : Tag d) (w : α → Bits d) (h : Mux.Inputs P w) :
    Ready P (fun x ↦ v (w x)) (2*d) := by
  let I := {u : Bits d // v u = true}
  have hi : Fintype.card I ≤ 2^d :=
    (Fintype.card_subtype_le _).trans_eq (Filler.size _)
  have he := Ready.any_of_card _ hi
    (fun u ↦ h.test u.val hd Nat.lt_two_pow_self.le)
  apply (he.mono (by omega : d+d ≤ 2*d)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [I]

def corrected (d b r : ℕ) (i : Fin (dictionarySize d)) : Table (height d b+r) := fun x ↦
  addColumn (raw d b r x).1 ((join (dictionarySize d) b (raw d b r x).2).1) i

def unchanged (d b r : ℕ) (i : Fin b) : Table (height d b+r) := fun x ↦
  (join (dictionarySize d) b (raw d b r x).2).2 i

variable {A : Wires (height d b+r)}

private theorem fixed_bit (hp : pins (height d b+r) ⊆ A) (hd : 1 ≤ d)
    (i : Fin (dictionarySize d)) :
    Ready (fun g ↦ (g,0) ∈ A) (corrected d b r i) (2*d+1) := by
  have hw : Mux.Inputs (fun g ↦ (g,0) ∈ A) (fun x ↦ (raw d b r x).1) :=
    fun j ↦ hp (mem_pins ((j.castAdd _).castAdd _))
  have hs := short hd ((label d).symm i) _ hw
  have hu := Ready.input (P := fun g ↦ (g,0) ∈ A)
    (hp (mem_pins ((Fin.natAdd d (i.castAdd b)).castAdd r)))
  exact Ready.gate (· ^^ ·) (hu.mono (Nat.zero_le _)) hs

private theorem fixed_indicator (hp : pins (height d b+r) ⊆ A) (hd : 1 ≤ d)
    (hr : 2*d+1+2^d ≤ R) (u : Bits (dictionarySize d)) :
    Make A (indicator (corrected d b r) u) R (2^R) := by
  have he := Ready.eq_bits (P := fun g ↦ Ready (fun f ↦ (f,0) ∈ A) g (2*d+1))
    (corrected d b r) u (Nat.two_pow_pos d) le_rfl (fixed_bit hp hd)
  exact ((substitute he (fun _ hg ↦ hg)).mono hr).make

def indexBit (d b r : ℕ) (s : Fin (2^(dictionarySize d+b))) : Table (height d b+r) :=
  fun x ↦ decide ((place d b r x).1 = s)

private theorem indexBit_eq (s : Fin (2^(dictionarySize d+b))) (x : Bits (height d b+r)) :
    let u := join (dictionarySize d) b ((Shallow.code _).symm s)
    indexBit d b r s x =
      (indicator (corrected d b r) u.1 x && indicator (unchanged d b r) u.2 x) := by
  intro u
  apply Bool.eq_iff_iff.mpr
  simp only [indexBit,place_eq,indicator,Bool.and_eq_true,decide_eq_true_eq]
  rw [← Equiv.eq_symm_apply,← (join (dictionarySize d) b).injective.eq_iff,
    classBits,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply,Prod.ext_iff]
  rfl

theorem indicators (hc : Bank A c) (hp : pins (height d b+r) ⊆ A)
    (hd : 1 ≤ d) (hr : 2*d+1+2^d ≤ R) (hb : 2*R+4 ≤ b) (hb' : b ≤ 2^R) :
    Bank (family (indexBit d b r) (R+2) ∪ A) (c+4*2^(dictionarySize d+b)) := by
  let L := dictionarySize d
  let f := corrected d b r
  let g := unchanged d b r
  let A₁ := family (indicator f) R ∪ A
  let A₂ := family (indicator g) (R+1) ∪ A₁
  have h₁ : Bank A₁ (c + 2^L*2^R) := by
    simpa [Bits,L] using hc.many (indicator f) (fixed_indicator hp hd hr)
  have h₂ : Bank A₂ (c + 2^L*2^R + 2*2^b) :=
    h₁.indicators g hb (by have := Nat.two_pow_pos d; omega) hb' (fun i ↦
      Or.inr (hp (mem_pins ((Fin.natAdd d (Fin.natAdd L i)).castAdd r))))
  have mk (s : Fin (2^(L+b))) : Make A₂ (indexBit d b r s) (R+2) 1 := by
    let u := join L b ((Shallow.code _).symm s)
    have hl : (indicator f u.1,R) ∈ A₂ := Or.inr (Or.inl (mem_family _ _ _))
    have hg : (indicator g u.2,R+1) ∈ A₂ := Or.inl (mem_family _ _ _)
    apply (Make.gate (· && ·) ((Make.input hl).mono (Nat.le_succ _) le_rfl)
      (Make.input hg)).congr
    exact fun x ↦ (indexBit_eq s x).symm
  have h₃ := h₂.many _ mk
  refine h₃.weaken (Set.union_subset_union_right _
    (Set.subset_union_right.trans Set.subset_union_right)) ?_
  rw [Fintype.card_fin,Nat.mul_one,← pow_add]
  have h₁' : 2^(L+R) ≤ 2^(L+b) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂' : 2^b ≤ 2^(L+b) := Nat.pow_le_pow_right (by decide) (by omega)
  change _ ≤ c+4*2^(L+b)
  omega

end SuperlinearMcsp.RowClass
