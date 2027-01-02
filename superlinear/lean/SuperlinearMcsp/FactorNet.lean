/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic

/-!
# Binary factor networks with bounded arity (§8.1)

A local factor sees exactly the bits at its labelled ports. The incidence
equation is tested against every natural-valued function on labels, so it
counts ports even when several ports of one factor have the same label.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet

open scoped Classical

structure Cell (X R : Type) where
  size : ℕ
  degree : size ≤ 3
  port : Fin size → X
  factor : (Fin size → Bool) → R

variable {X Y R : Type}

def Cell.map (p : X → Y) (a : Cell X R) : Cell Y R :=
  ⟨a.size, a.degree, p ∘ a.port, a.factor⟩

def Cell.mass (a : Cell X R) (u : X → ℕ) := ∑ i, u (a.port i)

def Cell.eval (a : Cell X R) (u : X → Bool) := a.factor (u ∘ a.port)

@[simp] theorem Cell.map_mass (p : X → Y) (a : Cell X R) (u : Y → ℕ) :
    (a.map p).mass u = a.mass (u ∘ p) := rfl

@[simp] theorem Cell.map_eval (p : X → Y) (a : Cell X R) (u : Y → Bool) :
    (a.map p).eval u = a.eval (u ∘ p) := rfl

structure Net (X R : Type) [Fintype X] where
  V : Type
  E : Type
  [vertices : Fintype V]
  [edges : Fintype E]
  cell : V → Cell (X ⊕ E) R
  incidence : ∀ (g : X → ℕ) (h : E → ℕ),
    ∑ i, (cell i).mass (Sum.elim g h) = (∑ i, g i) + 2 * ∑ i, h i

attribute [instance] Net.vertices Net.edges

namespace Net

variable [Fintype X] [Fintype Y]

abbrev order (D : Net X R) := Fintype.card D.V
abbrev width (D : Net X R) := Fintype.card D.E

def eval [CommSemiring R] (D : Net X R) (x : X → Bool) :=
  ∑ e : D.E → Bool, ∏ i, (D.cell i).eval (Sum.elim x e)

variable {Z F : Type} [Fintype Z] [Fintype F]

abbrev Conserves (p : X → Y ⊕ F) (a : Z → Cell (Y ⊕ F) R) :=
  ∀ (g : Y → ℕ) (h : F → ℕ),
    (∑ i, Sum.elim g h (p i)) + (∑ i, (a i).mass (Sum.elim g h)) =
    (∑ i, g i) + 2 * ∑ i, h i

def extend (p : X → Y ⊕ F) (E : Type) : X ⊕ E → Y ⊕ (F ⊕ E) :=
  Sum.elim (Sum.map id Sum.inl ∘ p) (Sum.inr ∘ Sum.inr)

omit [Fintype X] [Fintype Y] [Fintype F] in
theorem split_extend {B E : Type} (p : X → Y ⊕ F) (g : Y → B) (h : F ⊕ E → B) :
    Sum.elim g h ∘ extend p E =
      Sum.elim (Sum.elim g (h ∘ Sum.inl) ∘ p) (h ∘ Sum.inr) := by
  funext i
  cases i with
  | inl i => simp only [extend, Function.comp_apply, Sum.elim_inl]; cases p i <;> rfl
  | inr i => rfl

omit [Fintype Y] [Fintype F] in
theorem split_inl {B E : Type} (g : Y → B) (h : F ⊕ E → B) :
    Sum.elim g h ∘ Sum.map id Sum.inl = Sum.elim g (h ∘ Sum.inl) := by
  funext i
  cases i <;> rfl

/-- Add a layer of cells and expose the old interface through a wiring map. -/
def attach (D : Net X R) (p : X → Y ⊕ F) (a : Z → Cell (Y ⊕ F) R)
    (ok : Conserves p a) : Net Y R where
  V := Z ⊕ D.V
  E := F ⊕ D.E
  cell := Sum.elim (fun i ↦ (a i).map (Sum.map id Sum.inl))
    (fun i ↦ (D.cell i).map (extend p D.E))
  incidence := by
    intro g h
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type h]
    simp only [Sum.elim_inl, Sum.elim_inr, Cell.map_mass, split_inl, split_extend]
    rw [D.incidence]
    have := ok g (h ∘ Sum.inl)
    simp only [Function.comp_apply] at *
    omega

variable (D : Net X R) (p : X → Y ⊕ F) (a : Z → Cell (Y ⊕ F) R) (ok : Conserves p a)

theorem attach_order : (D.attach p a ok).order = Fintype.card Z + D.order :=
  Fintype.card_sum

theorem attach_width : (D.attach p a ok).width = Fintype.card F + D.width :=
  Fintype.card_sum

theorem attach_eval [CommSemiring R] (y : Y → Bool) :
    (D.attach p a ok).eval y = ∑ f : F → Bool,
      (∏ i, (a i).eval (Sum.elim y f)) * D.eval (Sum.elim y f ∘ p) := by
  unfold eval
  unfold attach
  dsimp only
  let _ : DecidableEq (F ⊕ D.E) := fun _ _ ↦ Classical.propDecidable _
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow F D.E Bool).symm,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Cell.map_eval, split_inl, split_extend]
  rfl


theorem attach_fixed [CommSemiring R] (y : Y → Bool) (f : F → Bool)
    (ha : ∀ u, (∏ i, (a i).eval (Sum.elim y u)) = if u = f then 1 else 0) :
    (D.attach p a ok).eval y = D.eval (Sum.elim y f ∘ p) := by
  rw [attach_eval]
  simp only [ha, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']

end Net

end SuperlinearMcsp.FactorNet
