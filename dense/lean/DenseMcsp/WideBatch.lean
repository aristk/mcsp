/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod

set_option linter.unusedSectionVars false

/-!
# Batches of gates with a common label

If `G` gates carry labels in `Λ`, and `|Sf| (|Pf| + |Λ|) ≤ |G|`, then every element of `Pf` can be
given a *batch* of `|Sf|` gates with one common label, the batches being pairwise disjoint.
-/

namespace DenseMcsp

open scoped Classical

theorem batching {G Λ Pf Sf : Type} [Fintype G] [Fintype Λ] [Fintype Pf] [Fintype Sf]
    (lab : G → Λ) (hSf : 0 < Fintype.card Sf)
    (h : Fintype.card Sf * (Fintype.card Pf + Fintype.card Λ) ≤ Fintype.card G) :
    ∃ asg : Pf × Sf → G, Function.Injective asg ∧ ∀ p t t', lab (asg (p, t)) = lab (asg (p, t')) := by
  set L := Fintype.card Sf with hL
  let c : Λ → ℕ := fun l => Fintype.card {g // lab g = l}
  let wqq : Λ → ℕ := fun l => c l / L
  let Bt := Σ l : Λ, Fin (wqq l)
  have hG : ∑ l, c l = Fintype.card G := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv lab)
  have hc : ∀ l, c l ≤ L * wqq l + (L - 1) := by
    intro l
    have h1 := Nat.div_add_mod (c l) L
    have h2 := Nat.mod_lt (c l) hSf
    simp only [wqq]
    omega
  have hsum : ∑ l, c l ≤ L * ∑ l, wqq l + Fintype.card Λ * (L - 1) := by
    calc ∑ l, c l ≤ ∑ l, (L * wqq l + (L - 1)) := Finset.sum_le_sum fun l _ => hc l
      _ = L * ∑ l, wqq l + Fintype.card Λ * (L - 1) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
  have hBt : Fintype.card Pf ≤ Fintype.card Bt := by
    have hcard : Fintype.card Bt = ∑ l, wqq l := by simp [Bt, Fintype.card_sigma]
    rw [hcard]
    have : L * Fintype.card Pf ≤ L * ∑ l, wqq l := by
      have e : L * (Fintype.card Pf + Fintype.card Λ) = L * Fintype.card Pf + L * Fintype.card Λ :=
        by ring
      have e2 : Fintype.card Λ * (L - 1) ≤ L * Fintype.card Λ := by
        have : L - 1 ≤ L := Nat.sub_le _ _
        nlinarith [Nat.zero_le (Fintype.card Λ)]
      omega
    exact Nat.le_of_mul_le_mul_left this hSf
  obtain ⟨ι⟩ : Nonempty (Pf ↪ Bt) := Function.Embedding.nonempty_of_card_le hBt
  have he : ∀ l, Nonempty (Fin (wqq l) × Sf ↪ {g // lab g = l}) := by
    intro l
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod, Fintype.card_fin]
    have : wqq l * L ≤ c l := Nat.div_mul_le_self _ _
    exact this
  let e : ∀ l, Fin (wqq l) × Sf ↪ {g // lab g = l} := fun l => Classical.choice (he l)
  let Asg : Bt × Sf → G := fun bt => (e bt.1.1 (bt.1.2, bt.2)).1
  have hlab : ∀ bt, lab (Asg bt) = bt.1.1 := fun bt => (e bt.1.1 (bt.1.2, bt.2)).2
  have hAsg : Function.Injective Asg := by
    rintro ⟨⟨l, i⟩, t⟩ ⟨⟨l', i'⟩, t'⟩ hEq
    have h1 : l = l' := by
      have := hlab ⟨⟨l, i⟩, t⟩
      have h2 := hlab ⟨⟨l', i'⟩, t'⟩
      simp only at this h2
      rw [← this, ← h2]; exact congrArg lab hEq
    subst h1
    have : e l (i, t) = e l (i', t') := Subtype.ext hEq
    have := (e l).injective this
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    rfl
  refine ⟨fun pt => Asg (ι pt.1, pt.2), ?_, ?_⟩
  · intro x y hxy
    have := hAsg hxy
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (ι.injective this.1) this.2
  · intro p t t'
    simp only [hlab]

end DenseMcsp
