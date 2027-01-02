/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleRuleEval

/-!
# Each external bit occurs in exactly one packet

Counting only the external ports, before filling any dummy slots, gives
the total exactly. This includes the block-index bits of a verifier.
-/

noncomputable section

namespace SuperlinearMcsp.BundleRules

open FactorNet XorNetwork Router WordRead
open scoped Classical

variable {X M E : Type} {ℓ p w d : ℕ}

variable (s : ℓ = p+w) (f : M → Word ℓ)
variable (x : Word ℓ × X → Bool) (i : Word p)
variable [Fintype X] [Fintype M] (B : Net (Interface X M) (ZMod 2))

theorem payload_length (v : B.V) :
    (payload s x B (i,v)).length = ∑ k : Fin (B.cell v).size,
      (block s x i (BundleEnds.index B ⟨v,k⟩)).length := by
  rw [payload,bank,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  symm
  apply Fintype.sum_of_injective (fun k : Fin (B.cell v).size ↦ k.castLE (B.cell v).degree)
  · exact fun _ _ he ↦ Fin.ext (congrArg (fun a : Fin 3 ↦ a.val) he)
  · intro j hj
    have hu : ¬ j.val < (B.cell v).size := fun h ↦ hj ⟨⟨j.val,h⟩,rfl⟩
    simp [parts,hu]
  · intro k
    simp [parts,k.isLt]

theorem payload_bound (a : Word p × B.V) :
    (payload s x B a).length ≤ 3 * 2^w := by
  obtain ⟨b,v⟩ := a
  rw [payload_length]
  calc
    _ ≤ ∑ _ : Fin (B.cell v).size, 2^w := by
      apply Finset.sum_le_sum
      intro k _
      cases BundleEnds.index B ⟨v,k⟩ with
      | inl t => exact List.length_ofFn.le
      | inr e => exact Nat.zero_le _
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^w) (B.cell v).degree

theorem payload_total :
    ∑ a, (payload s x B a).length = 2^ℓ * Fintype.card X := by
  rw [Fintype.sum_prod_type]
  have hc (i : Word p) : (∑ v, (payload s x B (i,v)).length) =
      Fintype.card X * 2^w := by
    let u (b : BundleEnds.End X M B.E) := (block s x i b).length
    calc
      _ = ∑ a : B.Port, u (BundleEnds.index B a) := by
        rw [Fintype.sum_sigma]
        exact Fintype.sum_congr _ _ fun v ↦ payload_length s x i B v
      _ = ∑ b, u b := Equiv.sum_comp _ _
      _ = _ := by simp [Fintype.sum_sum_type,u,block]
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [s,pow_add]
  ring

end SuperlinearMcsp.BundleRules
