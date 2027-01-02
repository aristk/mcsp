/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleIndex
import SuperlinearMcsp.WordRead
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Repeated graphs with numbered slots

An edge carries one variable-length field. Its ends are always two
distinct slots, even if they belong to the same vertex. This includes
empty slots, whose fields have one possible value.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork

open Router ShiftLeg WordRead
open scoped Classical

structure Shape (V E : Type) (p d : ℕ) where
  port : E × Fin 2 ≃ V × Fin d
  shift : E → Word p

abbrev Width (p : ℕ) (E : Type) := Word p × E → ℕ
abbrev Factor (p d : ℕ) (V R : Type) := Word p → V → (Fin d → Bits) → R
abbrev Fields {p : ℕ} {E : Type} (w : Width p E) :=
  (e : Word p × E) → Fin (w e) → Bool

variable {V E R : Type} {p d : ℕ}

namespace Shape

variable (S : Shape V E p d)

def side (i : Word p) (e : E) (k : Fin 2) : Word p :=
  if k = 0 then i else xor i (S.shift e)

@[simp] theorem side_cancel (i : Word p) (e : E) (k : Fin 2) :
    S.side (S.side i e k) e k = i := by
  by_cases hk : k = 0 <;> simp [side,hk]

def incidence : (Word p × E) × Fin 2 ≃ Word p × V × Fin d where
  toFun a := (S.side a.1.1 a.1.2 a.2,S.port (a.1.2,a.2))
  invFun a :=
    let ek := S.port.symm a.2
    ((S.side a.1 ek.1 ek.2,ek.1),ek.2)
  left_inv := by
    rintro ⟨⟨i,e⟩,k⟩
    simp
  right_inv := by
    rintro ⟨i,slot⟩
    simp

def edge (i : Word p) (v : V) (j : Fin d) : Word p × E := (S.incidence.symm (i,v,j)).1

theorem edge_at (i : Word p) (e : E) (k : Fin 2) :
    S.edge i (S.port (e,k)).1 (S.port (e,k)).2 = (S.side i e k,e) := by
  simp [edge,incidence]

def inputs (z : Word p × E → Bits) (i : Word p) (v : V) : Fin d → Bits :=
  fun j ↦ z (S.edge i v j)

@[simp] theorem input_at (z : Word p × E → Bits) (i : Word p) (e : E) (k : Fin 2) :
    S.inputs z i (S.port (e,k)).1 (S.port (e,k)).2 = z (S.side i e k,e) := by
  rw [inputs,edge_at]

variable [Fintype V] [Fintype E]

include S in
theorem size : Fintype.card E * 2 = Fintype.card V * d := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_congr S.port

theorem mass {A : Type} [AddCommMonoid A] (g : Word p × E → A) :
    (∑ i, ∑ v, ∑ j, g (S.edge i v j)) = ∑ a, (g a + g a) := by
  let f (u : Word p × V × Fin d) := g (S.edge u.1 u.2.1 u.2.2)
  have he (u : (Word p × E) × Fin 2) : f (S.incidence u) = g u.1 := by
    simp [f,edge]
  have h := Equiv.sum_comp S.incidence f
  simp only [he,Fintype.sum_prod_type,Fin.sum_univ_two] at h
  rw [Fintype.sum_prod_type]
  exact h.symm

def eval [CommSemiring R] (w : Width p E) (F : Factor p d V R) : R :=
  ∑ z : Fields w, ∏ i, ∏ v, F i v (S.inputs (fun a ↦ List.ofFn (z a)) i v)

end Shape

end SuperlinearMcsp.RegularNetwork
