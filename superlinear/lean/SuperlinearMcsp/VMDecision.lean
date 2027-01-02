/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMLayoutCases
import SuperlinearMcsp.VMScore

/-!
# Choosing a layout from the packed comparison bits
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Columns

open Expr WordRead SharedStreams Router Column
open scoped Classical

variable {a k g j L M n p l : ℕ} {S T I X : Type} {ro s : Data a}

open Fragment

variable {N B b : ℕ} {P : T → Prop} {z : T → Column.Tape S L}

/-- A layout predicate with a common number of terms in every comparison. -/
structure Decision (z : T → Column.Tape S L) (n N B : ℕ) (P : T → Prop) where
  parts : Fin n → Bool → Column.Score z n N B
  test : (Fin n → Bool) → Prop
  spec : ∀ t, P t ↔ test (fun i ↦ decide ((parts i false).value t ≤ (parts i true).value t))

def decideLayout (hp : Decides z (fun _ ↦ True) n N B P) : Decision z n N B P :=
  ⟨_,_,(standardize hp).choose_spec.choose_spec⟩

abbrev TestSlot (n : ℕ) := (Fin n × Bool) ⊕ Unit

namespace Decision

variable (h : L = g+j) (D : Decision z n N B P) (loc : TestSlot n → ℕ)

def bits (t : T) : Fin n → Bool :=
  fun i ↦ decide ((D.parts i false).value t ≤ (D.parts i true).value t)

def answer : ℕ → ℕ := Function.extend VM.Score.encode
  (fun w : Fin n → Bool ↦ (decide (D.test w)).toNat) (fun _ ↦ 0)

def last (m : ℕ) : Expr := peek (bin .plus (.const m) (cell 10))

theorem last_size (m : ℕ) : (last m).cost = 7 := rfl

theorem finish [Fintype S] {m : ℕ} {t : T} (ht : Slices.Tape s k 16 (packed (z t)))
    (hv : Countdown.Value s 10 (VM.Score.encode (D.bits t)))
    (hn : n ≤ b) (ha : 1 ≤ a) (hf : localSize a + 7 ≤ half a)
    (hr : Loaded ro m b D.answer) :
    (user a (last m)).Runs ro s 7 (fun u ↦
      Slices.Tape u k 16 (packed (z t)) ∧ (u (first a) ≠ 0 ↔ P t)) := by
  have he : D.answer (VM.Score.encode (D.bits t)) = (decide (D.test (D.bits t))).toNat :=
    VM.Score.encode_injective.extend_apply _ _ _
  have hx := Countdown.read ro (show 10 < localSize a by have := ht.fits; omega) hv
  have hb : D.answer (VM.Score.encode (D.bits t)) < 2 ^ a := by
    rw [he]
    exact (Bool.toNat_le _).trans_lt (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega))
  have hg : Gives ro s (last m) _ := hr hx
    ((VM.Score.encode_lt _).trans_le (Nat.pow_le_pow_right (by decide) hn)) hb
  rw [he] at hg
  have hf' := Nat.add_le_add_left (VM.Score.depth_le_cost (last m)) (localSize a)
  apply (user_run (last m) ro (AgreeBelow.refl _ s) (hf'.trans hf)).weaken le_rfl
  intro u hu
  refine ⟨VM.Score.tape_agree ht hu.1, ?_⟩
  rw [first,hu.2,D.spec]
  change Expr.eval ro s (last m) ≠ 0 ↔ D.test (D.bits t)
  rw [Ne,Fin.ext_iff,Fin.val_zero,hg,Bool.toNat_eq_zero,decide_eq_false_iff_not,not_not]

variable [Fintype S]

def tables : TestSlot n → ℕ → ℕ
  | .inl (i,b') => (Sums.ask h (D.parts i b')).table
  | .inr _ => D.answer

def code (k : ℕ) (i : Fin n) (side : Bool) :=
  Sums.expr h (D.parts i side) k 16 (loc (.inl (i,side)))

def run (k a : ℕ) : Fragment a :=
  VM.Score.program g (D.code h loc k) ;;ᵥ user a (last (loc (.inr ())))

theorem equal (loc' : TestSlot n → ℕ) :
    (D.run h loc k a).size = (D.run h loc' k a).size := by
  have hh : (VM.Score.program (a := a) g (D.code h loc k)).size =
      (VM.Score.program (a := a) g (D.code h loc' k)).size :=
    VM.Score.program_size_congr g _ _ (fun i side r ↦
      Sums.equal h (D.parts i side) r (loc' (.inl (i,side))))
  simp only [run,Fragment.seq,user_size,last_size,hh]

end Decision

end SuperlinearMcsp.WordBlock.VM.Columns
