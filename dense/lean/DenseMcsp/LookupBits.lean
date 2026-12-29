/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.Bank
import DenseMcsp.StoreXor

set_option linter.unusedSectionVars false

/-!
# Lookup of arbitrary functions of address wires

`allBits'` is stated for two address fields. Here the address is a vector of wires `X : Fin (a+b) → Table n`
(the first `a` wires form the high field, the other `b` the low field) and the stored function is
an arbitrary `data j : (Fin (a+b) → Bool) → Bool`.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank Research.MultiLookup
open scoped Classical

variable {n a b g l : ℕ} {A : Set (Table n)} {k : ℕ} {J : Type} [Fintype J]

theorem append_split (x : Fin (a + b) → Bool) :
    x = Fin.append (fun i : Fin a => x (Fin.castAdd b i)) (fun i : Fin b => x (Fin.natAdd a i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

theorem lookup_bits (h : Store A k) (X : Fin (a + b) → Table n) (hX : ∀ i, X i ∈ A)
    (room : 2^b ≤ (g+1)*l) (data : J → (Fin (a + b) → Bool) → Bool) :
    Store (Set.range (fun j x => data j (fun i => X i x)) ∪ A)
      (k + (2*2^a + 2*2^b + (g+1)*2^l + Fintype.card J * (2^a*(g+1) + 2^a))) := by
  have := allBits' h (fun i : Fin a => X (Fin.castAdd b i)) (fun i : Fin b => X (Fin.natAdd a i))
    (fun i => hX _) (fun i => hX _) room (fun j hi lo => data j (Fin.append hi lo))
  refine this.keep ?_ (le_refl _)
  rintro f (⟨j, rfl⟩ | hf)
  · left
    refine ⟨j, ?_⟩
    funext x
    show data j (Fin.append _ _) = data j (fun i => X i x)
    congr 1
    exact (append_split (fun i => X i x)).symm
  · exact Or.inr hf

/-- Input wires as tables. -/
def xin (n : ℕ) (i : Fin n) : Table n := fun x => x i

theorem xin_mem (n : ℕ) : ∀ i, xin n i ∈ Set.range (xin n) := fun i => ⟨i, rfl⟩

/-- Selecting the output column `eN (j-bits)` of a vector of tables by the `j`-wires. -/
theorem select_store {N : ℕ} (h : Store A k) {r : ℕ} (J : Fin r → Table n) (hJ : ∀ i, J i ∈ A)
    (eN : (Fin r → Bool) ≃ Fin N) (Z : Fin N → Table n) (hZ : ∀ c, Z c ∈ A) :
    Store (insert (fun x => decide (Z (eN (fun i => J i x)) x = true)) A)
      (k + (2 * 2 ^ r + N + N)) := by
  have dec := h.decoder J hJ
  let sel : Fin N → Table n := fun c x => test J (eN.symm c) x && Z c x
  have bk := dec.bulk sel 1 (fun c B j sub hb =>
    hb.gate (fun p q => p && q) (sub (Or.inl ⟨_, rfl⟩)) (sub (Or.inr (hZ c))))
  have jn := join bk sel (fun c => Or.inl ⟨c, rfl⟩)
  have e : anyBit sel = fun x => decide (Z (eN (fun i => J i x)) x = true) := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [anyBit, sel, test, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc, hz⟩
      have : eN (fun i => J i x) = c := by rw [hc]; simp
      rw [this]; exact hz
    · intro hz
      refine ⟨eN (fun i => J i x), ?_, hz⟩
      simp
  rw [e] at jn
  refine jn.keep ?_ (by simp; omega)
  rintro y (rfl | hy)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Or.inr (Or.inr hy))

end DenseMcsp
