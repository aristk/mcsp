/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FactorGate

/-!
# A degree-three network for every binary circuit (§8.1)

A circuit of cost s contributes three cells per gate and at most five
internal edges per gate. Guessing r bits adds r independent internal edges.
There is no assumption on fan-out or on the use of any primary input.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet

open Research.B2 Sum
open scoped Classical

variable {X Y F R : Type} {n r : ℕ}

namespace Net

variable [CommSemiring R]

/-- Every input has a terminating factor. Only port zero is inspected. -/
def accept (R : Type) [CommSemiring R] (n : ℕ) : Net (Fin (n+1)) R where
  V := Fin (n+1)
  E := Empty
  cell := fun i ↦ unary (inl i) (fun b ↦ if i = 0 then if b then 1 else 0 else 1)
  incidence := by intro g h; simp

theorem accept_eval (x : Fin (n+1) → Bool) :
    (accept R n).eval x = if x 0 then 1 else 0 := by
  unfold eval accept
  dsimp only
  rw [Fintype.sum_unique]
  simp only [eval_unary, elim_inl]
  exact Fintype.prod_ite_eq' 0 (fun i ↦ if x i then 1 else (0 : R))

theorem accept_order : (accept R n).order = n+1 := Fintype.card_fin _

theorem accept_width : (accept R n).width = 0 := Fintype.card_empty

variable [Fintype X] [Fintype Y] [Fintype F]

/-- Guess the F-bits once each. The new source cell evaluates to one on
both possible values, including when its old sink was also constant one. -/
def hide (D : Net X R) (p : X ≃ Y ⊕ F) : Net Y R :=
  D.attach p (fun i : F ↦ unary (inr i) (fun _ ↦ 1)) (by
    intro g h
    rw [Equiv.sum_comp p (Sum.elim g h), Fintype.sum_sum_type]
    simp only [elim_inl, elim_inr, mass_unary]
    omega)

theorem hide_order (D : Net X R) (p : X ≃ Y ⊕ F) :
    (D.hide p).order = Fintype.card F + D.order := by rw [hide, attach_order]

theorem hide_width (D : Net X R) (p : X ≃ Y ⊕ F) :
    (D.hide p).width = Fintype.card F + D.width := by rw [hide, attach_width]

theorem hide_eval [DecidableEq F] (D : Net X R) (p : X ≃ Y ⊕ F) (x : Y → Bool) :
    (D.hide p).eval x = ∑ z : F → Bool, D.eval (Sum.elim x z ∘ p) := by
  rw [hide, attach_eval]
  simp only [eval_unary, Finset.prod_const_one, one_mul]
  apply Finset.sum_congr _ (by intros; rfl)
  exact congrArg (@Fintype.elems (F → Bool)) (Subsingleton.elim _ _)

end Net

variable (R : Type) [CommSemiring R]

def compile : {n : ℕ} → Circuit n → Net (Fin n) R
  | _, .output w => (Net.accept R _).feed w
  | _, .gate g a b tail => (compile tail).gate g a b

theorem compile_eval (c : Circuit n) (x : Fin n → Bool) :
    (compile R c).eval x = if c.eval x then 1 else 0 := by
  induction c with
  | output w =>
    rw [compile, Net.feed_eval, Net.accept_eval]
    rfl
  | gate g a b tail ih => rw [compile, Net.gate_eval, ih, Circuit.eval]

theorem compile_order (c : Circuit n) :
    (compile R c).order = n + 2 + 4*c.cost := by
  induction c with
  | output w => rw [compile, Net.feed_order, Net.accept_order, Circuit.cost]; omega
  | gate g a b tail ih => rw [compile, Net.gate_order, ih, Circuit.cost]; omega

theorem compile_width (c : Circuit n) :
    (compile R c).width ≤ 2 + 5*c.cost := by
  induction c with
  | output w =>
    rw [compile, Circuit.cost]
    exact (Net.feed_width _ _).trans (by rw [Net.accept_width])
  | gate g a b tail ih =>
    rw [compile, Circuit.cost]
    exact (Net.gate_width _ _ _ _).trans (by omega)

def test (n r : ℕ) (c : Circuit (n+r)) : Net (Fin n) R :=
  (compile R c).hide (finSumFinEquiv (m := n) (n := r)).symm

theorem test_order (c : Circuit (n+r)) :
    (test R n r c).order = n + 2*r + 2 + 4*c.cost := by
  rw [test, Net.hide_order, Fintype.card_fin, compile_order]
  omega

theorem test_width (c : Circuit (n+r)) :
    (test R n r c).width ≤ r + 2 + 5*c.cost := by
  rw [test, Net.hide_width, Fintype.card_fin]
  have := compile_width R c
  omega

theorem wire_append (x : Fin n → Bool) (z : Fin r → Bool) :
    Sum.elim x z ∘ finSumFinEquiv.symm = Fin.append x z := by
  funext i
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
  rw [Function.comp_apply, Equiv.symm_apply_apply]
  cases i with
  | inl i => exact (Fin.append_left x z i).symm
  | inr i => exact (Fin.append_right x z i).symm

theorem test_eval (c : Circuit (n+r)) (x : Fin n → Bool) :
    (test R n r c).eval x = ∑ z : Fin r → Bool,
      if c.eval (Fin.append x z) then 1 else 0 := by
  rw [test, Net.hide_eval]
  simp only [wire_append, compile_eval]

end SuperlinearMcsp.FactorNet
