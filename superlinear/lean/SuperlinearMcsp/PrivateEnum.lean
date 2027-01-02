/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.WeightedForest
import Mathlib.Algebra.BigOperators.Fin

/-!
# Turning the recursive bit sum into a sum over an exact encoding

Each fixed-length bit string is counted exactly once. An injective
encoding with the same cardinality is therefore sufficient.
-/

noncomputable section

namespace SuperlinearMcsp.Weighted

open WordRead
open scoped Classical

variable {p n : ℕ} {X : Type}

theorem bit_sum (n : ℕ) (f : Bits → ZMod p) :
    sumPrivate n f = ∑ x : Fin n → Bool, f (List.ofFn x) := by
  induction n generalizing f with
  | zero => simp [sumPrivate]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)
    rw [sumPrivate,ih (fun x ↦ f (false :: x)),ih (fun x ↦ f (true :: x))]
    conv_rhs =>
      rw [← Equiv.sum_comp e (fun x ↦ f (List.ofFn x)),Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
    exact add_comm _ _

theorem to_fn (x : Bits) (h : x.length = n) :
    ∃ y : Fin n → Bool, List.ofFn y = x := by
  subst n
  exact ⟨x.get,List.ofFn_get x⟩

theorem encode_sum [Fintype X] (a : X ≃ (Fin n → Bool)) (enc : X → Bits)
    (hlen : ∀ x, (enc x).length = n) (hinj : Function.Injective enc) (f : Bits → ZMod p) :
    sumPrivate n f = ∑ x, f (enc x) := by
  choose v hv using fun x ↦ to_fn _ (hlen x)
  have he : Function.Injective v := by
    intro x y he
    apply hinj
    rw [← hv,← hv,he]
  have hb := (Fintype.bijective_iff_injective_and_card v).mpr ⟨he,Fintype.card_congr a⟩
  rw [bit_sum,← Equiv.sum_comp (Equiv.ofBijective v hb) (fun x ↦ f (List.ofFn x))]
  exact Fintype.sum_congr _ _ fun x ↦ congrArg f (hv x)

end SuperlinearMcsp.Weighted
