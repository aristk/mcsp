/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.FactorGate
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Ring.Pi

/-!
# A family of input restrictions on one fixed graph (§12.1)

A local factor takes values in a function ring. Its argument selects the
address mask. Vertex, edge and port types are all independent of this
argument. Every exposed input is attached by its own equality cell.
-/

noncomputable section

namespace SuperlinearMcsp.FactorNet

open Sum
open scoped Classical

variable {X Y R M : Type}

def binary (i j : X) (v : Bool → Bool → R) : Cell X R :=
  ⟨2, by decide, Fin.cases i (fun _ ↦ j), fun x ↦ v (x 0) (x 1)⟩

@[simp] theorem mass_binary (i j : X) (v : Bool → Bool → R) (u : X → ℕ) :
    (binary i j v).mass u = u i + u j := by
  change (∑ l : Fin (1+1), u (Fin.cases i (fun _ ↦ j) l)) = _
  simp [Fin.sum_univ_succ]

@[simp] theorem eval_binary (i j : X) (v : Bool → Bool → R) (u : X → Bool) :
    (binary i j v).eval u = v (u i) (u j) := rfl

structure Pins (X Y : Type) [Fintype X] [Fintype Y] where
  read : X → Option Y
  once : ∀ g : Y → ℕ, (∑ i, (read i).elim 0 g) = ∑ j, g j

variable [Fintype X] [Fintype Y]

namespace Pins

variable (p : Pins X Y) (k : M → X → Bool)

def load (y : Y → Bool) (m : M) : X → Bool := fun i ↦ (p.read i).elim (k m i) y

variable (R : Type) [CommSemiring R]

def source (i : X) : Cell (Y ⊕ X) (M → R) :=
  match p.read i with
  | none => unary (inr i) (fun z m ↦ if z = k m i then 1 else 0)
  | some j => binary (inr i) (inl j) (fun z b _ ↦ if z = b then 1 else 0)

theorem conserves : Net.Conserves inr (p.source k R) := by
  intro g h
  have he (i : X) : (p.source k R i).mass (Sum.elim g h) =
      h i + (p.read i).elim 0 g := by
    unfold source
    cases p.read i <;> simp
  simp only [he, Finset.sum_add_distrib, p.once, Sum.elim_inr]
  omega

theorem source_eval (y : Y → Bool) (z : X → Bool) (m : M) (i : X) :
    (p.source k R i).eval (Sum.elim y z) m =
      if z i = p.load k y m i then 1 else 0 := by
  unfold source load
  cases p.read i <;> rfl

theorem sources (y : Y → Bool) (z : X → Bool) (m : M) :
    (∏ i, (p.source k R i).eval (Sum.elim y z) m) =
      if z = p.load k y m then 1 else 0 := by
  simp only [source_eval]
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end Pins

namespace Net

def constant (D : Net X R) (M : Type) : Net X (M → R) where
  V := D.V
  E := D.E
  cell := fun i ↦ ⟨(D.cell i).size, (D.cell i).degree, (D.cell i).port,
    fun z _ ↦ (D.cell i).factor z⟩
  incidence := D.incidence

variable [CommSemiring R] (D : Net X R) (p : Pins X Y) (k : M → X → Bool)

theorem constant_eval (x : X → Bool) (m : M) :
    (D.constant M).eval x m = D.eval x := by
  simp only [eval, Finset.sum_apply, Finset.prod_apply]
  rfl

def restrict : Net Y (M → R) :=
  (D.constant M).attach inr (p.source k R) (p.conserves k R)

theorem restrict_eval (y : Y → Bool) (m : M) :
    (D.restrict p k).eval y m = D.eval (p.load k y m) := by
  rw [restrict, attach_eval]
  simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, constant_eval,
    Pins.sources, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
  rfl

theorem restrict_order : (D.restrict p k).order = Fintype.card X + D.order := by
  rw [restrict, attach_order]
  rfl

theorem restrict_width : (D.restrict p k).width = Fintype.card X + D.width := by
  rw [restrict, attach_width]
  rfl

end Net

end SuperlinearMcsp.FactorNet
