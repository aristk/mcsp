/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Collected
import SuperlinearMcsp.WireWords
import SuperlinearMcsp.Switch

/-!
# Moving whole words according to a deterministic collector

The bound has to hold on every input, including a selection larger than
the promised threshold. Empty destinations receive the zero word.
-/

noncomputable section

namespace SuperlinearMcsp.ParityCost

open Research.B2 Research.LookupBank Research.WireBuild Wires LookupRows
open scoped Classical

variable {m q n w a : ℕ} {p : Collector m q} {A : Set (Table n)}

def flags (I : Type) [DecidableEq I] : Ports (Finset I) where
  live A x := ∀ i, (fun b ↦ decide (i ∈ x b)) ∈ A
  more hx h := fun i ↦ h (hx i)

def place (p : Collector m q) (s : Finset (Fin m)) (x : Fin m → Fin w → ZMod 2)
    (z : Fin q × Fin w) : ZMod 2 :=
  match p s z.1 with
  | none => 0
  | some i => x i z.2

def Moves (p : Collector m q) (w budget : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃A : Set (Table n)⦄ (s : Bits n → Finset (Fin m))
    (x : Bits n → Fin m → Fin w → ZMod 2),
    (∀ i, (fun b ↦ decide (i ∈ s b)) ∈ A) → (∀ i, Ready A (fun b ↦ x b i)) →
      Cost A (fun b ↦ place p (s b) (x b)) budget

abbrev Source (m w : ℕ) := Fin m ⊕ Fin m × Fin w

def gather (p : Collector m q) (w : ℕ) (u : Source m w → ZMod 2) :=
  place p (Finset.univ.filter (fun i ↦ u (.inl i) ≠ 0)) (fun i j ↦ u (.inr (i,j)))

theorem Moves.of_sc (h : DenseMcsp.SC (gather p w) a) : Moves p w a := by
  intro n A s x hs hx
  let z : Bundle n (Source m w) := fun b ↦
    Sum.elim (fun i ↦ val (decide (i ∈ s b))) (fun i ↦ x b i.1 i.2)
  have hz : Ready A z := by
    rintro (i|⟨i,j⟩)
    · change (fun b ↦ bit (val (decide (i ∈ s b)))) ∈ A
      simp only [Research.WireBuild.right]
      exact hs i
    · exact hx i j
  have he (b) : Finset.univ.filter (fun i ↦ z b (.inl i) ≠ 0) = s b := by
    ext i
    simp [z,val]
  have hr := hz.compute h
  unfold gather at hr
  simp only [he] at hr
  exact hr

theorem Moves.mono (h : Moves p w a) {b : ℕ} (hab : a ≤ b) : Moves p w b := by
  intro n A s x hs hx
  exact (h s x hs hx).mono hab

theorem Moves.with_default (h : Moves p w a) (hc : Constants A)
    {s : Bits n → Finset (Fin m)} {x : Bits n → Fin m → Fin w → ZMod 2}
    (hs : (flags (Fin m)).live A s) (hx : ∀ i, Ready A (fun b ↦ x b i))
    (d : Fin w → ZMod 2) :
    Cost A (fun b (z : Fin q × Fin w) ↦
      ((p (s b) z.1).map (x b)).getD d z.2) (m*w+(a+q*w)) := by
  let u : Bundle n (Fin m × Fin w) := fun b z ↦ x b z.1 z.2
  let v : Fin m × Fin w → ZMod 2 := fun z ↦ d z.2
  have hu : Ready A u := fun z ↦ hx z.1 z.2
  have hv := hu.plus (hc.fixed v)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
  apply hv.follow
  intro B hAB hb
  have hp := h s (fun b i j ↦ x b i j + d j)
    ((flags _).more hs hAB) (fun i j ↦ hb (i,j))
  apply hp.follow
  intro D hBD hd
  have hr := hd.plus ((hc.more (hAB.trans hBD)).fixed (fun z : Fin q × Fin w ↦ d z.2))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hr
  convert hr using 1
  funext b z
  have he (y d : ZMod 2) : y+d+d = y := by revert y d; decide
  simp only [Pi.add_apply,place]
  cases p (s b) z.1 <;> simp [he]

end SuperlinearMcsp.ParityCost
