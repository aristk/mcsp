/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WireEquality
import SuperlinearMcsp.GroupIndex

/-!
# Opening a shared field into two private fields

Multiplying by the product of equality indicators and summing over the
two ends gives the former single sum. The two ports are treated
separately, even when both belong to the same position.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork

open LocalProduct PairProtocol
open scoped Classical

variable {V E R I : Type} {p d : ℕ}

abbrev ends (w : I → ℕ) : I × Fin 2 → ℕ := fun x ↦ w x.1
abbrev Cut (w : I → ℕ) := Bus (ends w)

def copies (w : I → ℕ) (x : Bus w) : Cut w := fun a ↦ x a.1

def twoSides (w : I → ℕ) : Cut w ≃ Bus w × Bus w where
  toFun x := (fun i ↦ x (i,0), fun i ↦ x (i,1))
  invFun y := fun a ↦ if a.2 = 0 then y.1 a.1 else y.2 a.1
  left_inv := by
    intro x
    funext a
    obtain ⟨i,k⟩ := a
    by_cases hk : k = 0
    · subst k; rfl
    · rw [show k = 1 by omega]
      rfl
  right_inv _ := rfl

variable [CommSemiring R]

def agree (R : Type) [CommSemiring R] (w : I → ℕ) (x : Cut w) (i : I) :=
  check R (x (i,0)) (x (i,1))

theorem open_shared [Fintype I] [DecidableEq I] (w : I → ℕ) (f : Cut w → R) :
    (∑ x : Bus w, f (copies w x)) = ∑ x : Cut w, f x * ∏ i, agree R w x i := by
  let e := twoSides w
  have ha (x : Cut w) : (∏ i, agree R w x i) = check R (e x).1 (e x).2 :=
    check_prod (e x).1 (e x).2
  simp only [ha]
  rw [← Equiv.sum_comp e.symm,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply,check,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq]
  apply Fintype.sum_congr
  intro x
  have he : e.symm (x,x) = copies w x := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [he]

namespace Shape

variable (S : Shape V E p d) (w : Width p E)

def readCut (x : Cut w) (O : Group p V) (j : Fin d) : WordRead.Bits :=
  List.ofFn (x (S.endPort.symm (O,j)))

theorem read_copies (z : Fields w) (O : Group p V) :
    S.readCut w (copies w z) O = S.inputs (fun e ↦ List.ofFn (z e)) O.1 O.2 := rfl

variable [Fintype V] [Fintype E]

def score (F : Factor p d V R) (x : Cut w) :=
  ∏ O : Group p V, F O.1 O.2 (S.readCut w x O)

theorem cut_eval (F : Factor p d V R) :
    S.eval w F = ∑ x : Cut w, S.score w F x * ∏ e, agree R w x e := by
  rw [← open_shared]
  unfold score
  simp only [read_copies,Fintype.prod_prod_type]
  rfl

end Shape

end SuperlinearMcsp.RegularNetwork
