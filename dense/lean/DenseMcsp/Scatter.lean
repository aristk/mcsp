/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.StoreOps
import DenseMcsp.Bank

set_option linter.unusedSectionVars false

/-!
# Scattering a vector into the selected blocks

For each interval `k` a block `q_k` is selected by `rg` seed bits; the output at `(k, q, r)` is the
`r`-th value of interval `k` if `q` is the selected block and zero otherwise.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank Research.MultiLookup
open scoped Classical

variable {κ : Type} [Fintype κ] {rg P : ℕ}

theorem SC.scatter :
    SC (fun (x : (κ × Fin rg) ⊕ (κ × Fin P) → ZMod 2) (o : κ × (Fin rg → Bool) × Fin P) =>
        (if (fun i => x (Sum.inl (o.1, i))) = (fun i => val (o.2.1 i)) then (1 : ZMod 2) else 0) *
          x (Sum.inr (o.1, o.2.2)))
      (Fintype.card κ * (2 * 2 ^ rg) + Fintype.card κ * 2 ^ rg * P) := by
  intro n t A k hs ht
  let u : κ → Fin rg → Table n := fun kk i => t (Sum.inl (kk, i))
  have s1 := Store.bulk_sets hs (fun kk : κ => Set.range (test (u kk))) (2 * 2 ^ rg)
    (fun kk B j sub hb => hb.decoder (u kk) (fun i => sub (ht _)))
  let f : κ × (Fin rg → Bool) × Fin P → Table n := fun o x =>
    test (u o.1) o.2.1 x && t (Sum.inr (o.1, o.2.2)) x
  have s2 := s1.bulk f 1 (fun o B j sub hb =>
    hb.gate (fun p q => p && q)
      (sub (Or.inl (Set.mem_iUnion.mpr ⟨o.1, ⟨o.2.1, rfl⟩⟩))) (sub (Or.inr (ht _))))
  refine ⟨f, fun x o => ?_, s2.keep ?_ ?_⟩
  · simp only [f, val_and, test, u]
    congr 1
    by_cases h : (fun i => t (Sum.inl (o.1, i)) x) = o.2.1
    · have h' : (fun i => val (t (Sum.inl (o.1, i)) x)) = (fun i => val (o.2.1 i)) := by
        funext i; rw [← h]
      simp [h, h']
      rfl
    · have h' : ¬ (fun i => val (t (Sum.inl (o.1, i)) x)) = (fun i => val (o.2.1 i)) := by
        intro hh
        apply h
        funext i
        have := congrFun hh i
        cases ha : t (Sum.inl (o.1, i)) x <;> cases hb : o.2.1 i <;> simp_all [val]
      simp [h, h']
      rfl
  · rintro y (hy | hy)
    · exact Or.inl hy
    · exact Or.inr (Or.inr hy)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have e : Fintype.card κ * (2 ^ rg * P) = Fintype.card κ * 2 ^ rg * P := (Nat.mul_assoc _ _ _).symm
    omega

/-- `SC.scatter` with selectors read as vectors over `𝔽₂`. -/
theorem SC.scatterZ :
    SC (fun (x : (κ × Fin rg) ⊕ (κ × Fin P) → ZMod 2) (o : κ × (Fin rg → ZMod 2) × Fin P) =>
        (if (fun i => x (Sum.inl (o.1, i))) = o.2.1 then (1 : ZMod 2) else 0) *
          x (Sum.inr (o.1, o.2.2)))
      (Fintype.card κ * (2 * 2 ^ rg) + Fintype.card κ * 2 ^ rg * P) := by
  have h := (SC.scatter (κ := κ) (rg := rg) (P := P)).reindex_out
    (fun o : κ × (Fin rg → ZMod 2) × Fin P => (o.1, fun i => decide (o.2.1 i = 1), o.2.2))
  refine SC.congr h ?_
  funext x o
  have hb : ∀ v : ZMod 2, val (decide (v = 1)) = v := by decide
  simp only [hb]

end DenseMcsp
