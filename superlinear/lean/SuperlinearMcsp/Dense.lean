/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CountRare
import DenseMcsp.LookupBits

/-!
# Reusing the dense MCSP circuit framework (§2)

Both the inner and outer circuits are Kavanagh's binary circuits. The enumerator
counts functions, not circuit descriptions with multiplicity. For the lookup
cost no depth estimate is claimed.
-/

namespace SuperlinearMcsp.Tables

open Research.B2 Research.LookupBank DenseMcsp
open scoped Classical

/-- An enumerated truth table is a permissible positive answer in the gap problem
only if it has an inner circuit at the upper threshold. -/
noncomputable def smallTables (n s : ℕ) :=
  Finset.univ.filter fun x : Table n => MCSP x s

theorem count_scaled (n s s₀ : ℕ) (hs : s ≤ s₀) (hn : n + 2 ≤ s₀)
    (h₀ : 7 ≤ s₀) (hcap : s₀ * n ≤ 2 ^ n) :
    (smallTables n s).card * n ^ s₀ ≤ 2 ^ ((n + 8) * s₀) :=
  (Nat.mul_le_mul_right _ ((card_mcsp_le n s).trans
    (descCount_sum_le n s s₀ hs hn))).trans (count_mul_le n s₀ h₀ hcap)

theorem count_le (n s : ℕ) (hn : 0 < n) (hl : n + 2 ≤ s)
    (h₀ : 7 ≤ s) (hcap : s * n ≤ 2 ^ n) :
    (smallTables n s).card ≤ 2 ^ (s * n + 8 * s) := by
  have h := count_scaled n s s (Nat.le_refl _) hl h₀ hcap
  rw [Nat.add_mul, Nat.mul_comm n s] at h
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hn)).trans h

/-- Gate count for one arbitrary table on a split address. -/
def lookupCost (a b g l : ℕ) :=
  2 * 2 ^ a + 2 * 2 ^ b + (g + 1) * 2 ^ l + (2 ^ a * (g + 1) + 2 ^ a)

theorem lookup_one {a b g l : ℕ} (room : 2 ^ b ≤ (g + 1) * l)
    (data : Table (a + b)) : MCSP data (lookupCost a b g l) := by
  let X : Fin (a + b) → Table (a + b) := fun i x => x i
  have hs : Store (Set.range X) 0 := start (a + b)
  have he := lookup_bits (J := Fin 1) hs X (fun i => ⟨i, rfl⟩) room (fun _ => data)
  have hf := he.finish (f := data) (Or.inl ⟨0, rfl⟩)
  simpa only [Fintype.card_fin, one_mul, zero_add, lookupCost] using hf

/-- The gap itself carries no promise. The hypotheses constrain only the
mandatory YES and NO cases, with the same circuit on every table. -/
def SolvesGap {n N : ℕ} (index : Fin N ≃ (Fin n → Bool)) (outer : Circuit N)
    (low high : ℕ) :=
  ∀ x : Table n, (MCSP x low → outer.eval (fun i => x (index i)) = true) ∧
    (outer.eval (fun i => x (index i)) = true → MCSP x high)

theorem restrict_cost {n u : ℕ} (c : Circuit n) (w : Fin n → Wire u) :
    (c.specialize w).cost ≤ c.cost := Circuit.cost_specialize c w

end SuperlinearMcsp.Tables
