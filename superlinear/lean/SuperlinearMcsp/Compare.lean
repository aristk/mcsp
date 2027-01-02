/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.WireGates
import SuperlinearMcsp.Stable

/-!
# Comparing records with tie-breaking information

A lower field leaves one bit recording how to break a tie in the
remaining fields. Reading more significant bits costs four gates per
bit. In a stack of fields the costs add.
-/

noncomputable section

namespace SuperlinearMcsp.Compare

open Research.B2 Research.LookupBank Research.WireBuild Wires
open scoped Classical

variable {α β I J : Type} [LinearOrder α] [LinearOrder β]
  {n h a c d : ℕ} {A : Set (Table n)}

def decideWith (x y : α) (z : Bool) : Bool := decide (x < y ∨ x = y ∧ z = true)

theorem decideWith_true (x y : α) : decideWith x y true = decide (x ≤ y) := by
  simp [decideWith,le_iff_lt_or_eq]

def low (x y z : Bool) := (!x && y) || ((x == y) && z)

theorem step (x y : ℕ) (z : Bool) :
    decideWith x y z = decideWith (x/2) (y/2) (low (x.testBit 0) (y.testBit 0) z) := by
  apply Bool.eq_iff_iff.mpr
  cases z <;> simp [decideWith,low,Nat.testBit_eq_decide_div_mod_eq] <;> omega

theorem low_build {x y z : Table n} (hx : x ∈ A) (hy : y ∈ A) (hz : Build A z a) :
    Build A (fun b ↦ low (x b) (y b) (z b)) (a+4) := by
  have hc := gate (gate (ready hx) (ready hy) (fun u v ↦ !u && v))
    (gate (gate (ready hx) (ready hy) (· == ·)) hz (· && ·)) (· || ·)
  exact Build_mono hc (by omega)

theorem word_build (x y : Bits n → ℕ) (z : Table n) (hw : ∀ b, x b < 2^h ∧ y b < 2^h)
    (hx : ∀ i < h, (fun b ↦ (x b).testBit i) ∈ A)
    (hy : ∀ i < h, (fun b ↦ (y b).testBit i) ∈ A) (hz : Build A z a) :
    Build A (fun b ↦ decideWith (x b) (y b) (z b)) (a+4*h) := by
  induction h generalizing x y z a with
  | zero =>
    have he (b) : decideWith (x b) (y b) (z b) = z b := by
      obtain ⟨hl,hr⟩ := hw b
      have hh : x b = y b := by simp at hl hr; omega
      simp [decideWith,hh]
    simpa only [he,Nat.mul_zero,Nat.add_zero] using hz
  | succ h ih =>
    have hv (b) : x b / 2 < 2^h ∧ y b / 2 < 2^h := by
      have := hw b
      rw [pow_succ] at this
      omega
    have hu := ih (fun b ↦ x b / 2) (fun b ↦ y b / 2) _ hv
      (fun i hi ↦ by simpa only [Nat.testBit_succ] using hx (i+1) (by omega))
      (fun i hi ↦ by simpa only [Nat.testBit_succ] using hy (i+1) (by omega))
      (low_build (hx 0 (by omega)) (hy 0 (by omega)) hz)
    have he := funext (fun b ↦ step (x b) (y b) (z b))
    rw [he]
    exact Build_mono hu (by omega)

def Available (E : α → I → ZMod 2) (c : ℕ) := ∀ {n a} {A : Set (Table n)}
    (x y : Bits n → α) (z : Table n), Ready A (E ∘ x) → Ready A (E ∘ y) →
    Build A z a → Build A (fun b ↦ decideWith (x b) (y b) (z b)) (a+c)

def bits (h : ℕ) (x : Fin (2^h)) (i : Fin h) := val (x.val.testBit i.val)

theorem available_bits (h : ℕ) : Available (bits h) (4*h) := by
  intro n a A x y z hx hy hz
  have ha (u : Bits n → Fin (2^h)) (hu : Ready A (bits h ∘ u)) (i : ℕ) (hi : i < h) :
      (fun b ↦ (u b).val.testBit i) ∈ A := by
    have he : encoded (bits h ∘ u) ⟨i,hi⟩ = fun b ↦ (u b).val.testBit i :=
      funext fun _ ↦ Research.WireBuild.right _
    exact he ▸ hu ⟨i,hi⟩
  exact word_build (fun b ↦ (x b).val) (fun b ↦ (y b).val) z
    (fun b ↦ ⟨(x b).isLt,(y b).isLt⟩) (ha _ hx) (ha _ hy) hz

def both (E : α → I → ZMod 2) (F : β → J → ZMod 2) (z : α ×ₗ β) : I ⊕ J → ZMod 2 :=
  Sum.elim (E (ofLex z).1) (F (ofLex z).2)

theorem lex_step (x y : α ×ₗ β) (z : Bool) :
    decideWith x y z = decideWith (ofLex x).1 (ofLex y).1
      (decideWith (ofLex x).2 (ofLex y).2 z) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨u,v⟩ := y
  apply Bool.eq_iff_iff.mpr
  simp only [decideWith,decide_eq_true_eq]
  change (toLex (a,b) < toLex (u,v) ∨ (a,b) = (u,v) ∧ z = true) ↔ _
  rw [Prod.Lex.toLex_lt_toLex,Prod.mk.injEq]
  simp only [and_or_left,and_assoc,or_assoc]
  rfl

theorem Available.lex {E : α → I → ZMod 2} {F : β → J → ZMod 2}
    (hu : Available E c) (hv : Available F d) : Available (both E F) (c+d) := by
  intro n a A x y z hx hy hz
  have hl := hv (fun b ↦ (ofLex (x b)).2) (fun b ↦ (ofLex (y b)).2) z
    (fun i ↦ hx (.inr i)) (fun i ↦ hy (.inr i)) hz
  have hr := hu (fun b ↦ (ofLex (x b)).1) (fun b ↦ (ofLex (y b)).1) _
    (fun i ↦ hx (.inl i)) (fun i ↦ hy (.inl i)) hl
  rw [funext fun b ↦ lex_step (x b) (y b) (z b)]
  exact Build_mono hr (by omega)

theorem Available.le {E : α → I → ZMod 2} (hu : Available E c)
    {x y : Bits n → α} (hx : Ready A (E ∘ x)) (hy : Ready A (E ∘ y)) :
    Build A (fun b ↦ decide (x b ≤ y b)) c := by
  simpa only [decideWith_true,Nat.zero_add] using hu x y _ hx hy (constant true)

end SuperlinearMcsp.Compare
