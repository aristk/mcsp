/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Mux
import SuperlinearMcsp.ShallowLayout

/-!
# One address literal per column in a class of rows
-/

noncomputable section

namespace SuperlinearMcsp.RowClass

open Research.B2 Filler Shallow
open ParityCost (join)
open scoped Classical

variable {h a d r b n : ℕ}

abbrev Tag (d : ℕ) := Bits d → Bool
abbrev dictionarySize (d : ℕ) := 2^(2^d)

theorem tag_card (d : ℕ) : Fintype.card (Tag d) = 2^(2^d) := by
  simp [Tag,Bits]

/-- Class and free subaddress. The order of rows is fixed before the
permutation and the data. -/
abbrev Split (h a d : ℕ) := Fin (2^h) ≃ Fin (2^a) × Bits d

def perm (e : Split h a d) (π : Equiv.Perm (Fin (2^a))) : Equiv.Perm (Fin (2^h)) :=
  (e.trans (π.prodCongr (Equiv.refl _))).trans e.symm

@[simp] theorem perm_apply (e : Split h a d) (π : Equiv.Perm (Fin (2^a))) (i : Fin (2^h)) :
    e (perm e π i) = (π (e i).1,(e i).2) := by
  simp [perm]
  rfl

def label (d : ℕ) : Tag d ≃ Fin (dictionarySize d) :=
  Fintype.equivOfCardEq (by simp [dictionarySize])

def delta (z : Bits d) (i : Fin (dictionarySize d)) : Bool :=
  (label d).symm i z

def addColumn (z : Bits d) : Equiv.Perm (Bits (dictionarySize d)) where
  toFun u i := u i ^^ delta z i
  invFun u i := u i ^^ delta z i
  left_inv u := funext fun i ↦ by simp
  right_inv u := funext fun i ↦ by simp

/-- The extra coordinates after the dictionary are not modified. -/
def classBits (b : ℕ) (z : Bits d) : Equiv.Perm (Bits (dictionarySize d+b)) :=
  ((join _ b).trans ((addColumn z).prodCongr (Equiv.refl _))).trans (join _ b).symm

def changeRows (d b : ℕ) : Equiv.Perm (Bits d × Bits (dictionarySize d+b)) where
  toFun u := (u.1,classBits b u.1 u.2)
  invFun u := (u.1,(classBits b u.1).symm u.2)
  left_inv u := by simp
  right_inv u := by simp

def split (d b : ℕ) : Split (d+(dictionarySize d+b)) (dictionarySize d+b) d :=
  (((Shallow.code _).symm.trans (join d _)).trans (changeRows d b)).trans
    ((Equiv.prodComm _ _).trans ((Shallow.code _).prodCongr (Equiv.refl _)))

def key (f : Tag d) : Fin (dictionarySize d) :=
  label d (fun z ↦ f z ^^ f (fun _ ↦ false))

def sign (s : Fin (2^(dictionarySize d+b))) (f : Tag d) : Bool :=
  (join (dictionarySize d) b ((Shallow.code _).symm s)).1 (key f) ^^ f (fun _ ↦ false)

def describe (s : Fin (2^(dictionarySize d+b))) (f : Tag d) : Tag d :=
  fun z ↦ f z ^^ f (fun _ ↦ false) ^^ sign (b := b) s f

theorem key_describe (s : Fin (2^(dictionarySize d+b))) (f : Tag d) :
    key (describe (b := b) s f) = key f := by
  unfold key
  congr 1
  funext z
  simp [describe]

abbrev height (d b : ℕ) := d+(dictionarySize d+b)

def raw (d b r : ℕ) (x : Bits (height d b+r)) :=
  (join d (dictionarySize d+b) (join (height d b) r x).1)

def place (d b r : ℕ) (x : Bits (height d b+r)) :=
  split d b (grid (height d b) r x).1

theorem place_eq (d b r : ℕ) (x : Bits (height d b+r)) :
    place d b r x = (Shallow.code _ (classBits b (raw d b r x).1 (raw d b r x).2),
      (raw d b r x).1) := by
  change split d b (Shallow.code _ (join (height d b) r x).1) = _
  simp only [split,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

/-- The code for a class uses g bits. Changing classes only changes
the sign, so a second occurrence needs one extra bit. -/
def datum (d b r : ℕ) (f : Tag d) : Table (height d b+r) := fun x ↦
  (join (dictionarySize d) b (raw d b r x).2).1 (key f) ^^ f (fun _ ↦ false)

theorem literal (d b r : ℕ) (f : Tag d) :
    Mux.Literal (fun G ↦ (G,0) ∈ pins (height d b+r)) (datum d b r f) := by
  refine ⟨_,!(f (fun _ ↦ false)),mem_pins ((Fin.natAdd d ((key f).castAdd b)).castAdd r),
    fun x ↦ ?_⟩
  change (x _ ^^ f (fun _ ↦ false)) = _
  cases f (fun _ ↦ false) <;> simp

theorem read_sign (d b r : ℕ) (s : Fin (2^(dictionarySize d+b))) (f : Tag d)
    (x : Bits (height d b+r)) (hx : (place d b r x).1 = s) :
    datum d b r (describe (b := b) s f) x = f (place d b r x).2 := by
  unfold datum
  rw [key_describe]
  rw [place_eq] at hx ⊢
  subst s
  simp only [describe,sign,classBits,Equiv.trans_apply,Equiv.symm_apply_apply,
    Equiv.apply_symm_apply,Equiv.prodCongr_apply,addColumn,Equiv.coe_fn_mk]
  simp [delta,key,Bool.xor_left_comm]

/-- A common set of column descriptions with one optional polarity bit. -/
structure Book (h a d r : ℕ) where
  rows : Split h a d
  bit : Tag d → Table (h+r)
  pin : ∀ v, Mux.Literal (fun G ↦ (G,0) ∈ pins (h+r)) (bit v)
  encode : Fin (2^a) → Tag d → Tag d
  read : ∀ s f x, (rows (grid h r x).1).1 = s →
    bit (encode s f) x = f (rows (grid h r x).1).2
  pair : ∀ s u f, ∃ e : Bool, ∀ x, (rows (grid h r x).1).1 = u →
    (bit (encode s f) x ^^ e) = f (rows (grid h r x).1).2

def book (d b r : ℕ) : Book (height d b) (dictionarySize d+b) d r where
  rows := split d b
  bit := datum d b r
  pin := literal d b r
  encode := describe (b := b)
  read := read_sign d b r
  pair := by
    intro s u f
    refine ⟨sign (b := b) s f ^^ sign (b := b) u f,fun x hx ↦ ?_⟩
    refine Eq.trans ?_ (read_sign d b r u f x hx)
    simp only [datum,key_describe,describe,Bool.xor_self,Bool.false_xor]
    simp

end SuperlinearMcsp.RowClass
