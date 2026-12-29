/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.TranspMap

set_option linter.unusedSectionVars false

/-!
# Cost of the transposed maps of the code construction
-/

namespace DenseMcsp

open Finset

theorem transp_sparse_eq {h : ℕ} (ρ : Fin (2 * h) → Fin 8 → Fin h) (y : Fin h → ZMod 2)
    (i : Fin (2 * h)) : transp (sparseMap ρ) y i = ∑ t : Fin 8, y (ρ i t) := by
  classical
  simp only [transp]
  have h1 : ∀ r, sparseMap ρ (Pi.single i 1) r = mult ρ i r := by
    intro r
    simp only [sparseMap, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [h1, mult]
  rw [← Finset.sum_fiberwise (univ : Finset (Fin 8)) (fun t => ρ i t) (fun t => y (ρ i t))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2] :
    ∀ t ∈ univ.filter (fun t => ρ i t = r), y (ρ i t) = y r), Finset.sum_const, nsmul_eq_mul]

theorem transp_sparse_cost {h : ℕ} (ρ : Fin (2 * h) → Fin 8 → Fin h) :
    HasCost (transp (sparseMap ρ)) (16 * h) := by
  classical
  have hd := HasCost.direct (transp (sparseMap ρ)) (fun _ => 8) (fun i => by
    have heq : (fun y : Fin h → ZMod 2 => transp (sparseMap ρ) y i) =
        ∑ t : Fin 8, (fun y : Fin h → ZMod 2 => y (ρ i t)) := by
      funext y
      rw [transp_sparse_eq]
      simp [Finset.sum_apply]
    rw [heq]
    have := treecost_sum (B := coordB h) (univ : Finset (Fin 8))
      (fun t => fun y : Fin h → ZMod 2 => y (ρ i t)) (fun t _ => TreeCost.base _ ⟨ρ i t, rfl⟩)
    simpa using this)
  have hs : (∑ _i : Fin (2 * h), 8) = 16 * h := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  rw [hs] at hd
  exact hd

theorem transp_mix_eq {L N' T : ℕ} (W : Fin N' → Fin T → Bool × Fin L) (y : Fin N' → ZMod 2)
    (i : Fin L) :
    transp (fun z : Fin L → ZMod 2 => fun k : Fin N' => mixVal T z (W k)) y i =
      ∑ p ∈ univ.filter (fun p : Fin N' × Fin T => (W p.1 p.2).1 = true ∧ (W p.1 p.2).2 = i),
        y p.1 := by
  classical
  simp only [transp, mixVal]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hf : (W k t).1 = true
  · by_cases hc : (W k t).2 = i
    · simp [hf, hc]
    · simp [hf, hc]
  · simp [hf]

theorem transp_mix_cost {L N' : ℕ} (W : Fin N' → Fin (2 ^ 14) → Bool × Fin L) :
    HasCost (transp (fun z : Fin L → ZMod 2 => fun k : Fin N' => mixVal (2 ^ 14) z (W k)))
      (N' * 2 ^ 14) := by
  classical
  let S : Fin L → Finset (Fin N' × Fin (2 ^ 14)) := fun i =>
    univ.filter (fun p : Fin N' × Fin (2 ^ 14) => (W p.1 p.2).1 = true ∧ (W p.1 p.2).2 = i)
  have hsum : ∑ i, (S i).card ≤ N' * 2 ^ 14 := by
    have h1 : ∑ i, (S i).card =
        ((univ : Finset (Fin N' × Fin (2 ^ 14))).filter fun p => (W p.1 p.2).1 = true).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin N' × Fin (2 ^ 14) => (W p.1 p.2).2)
        (t := (univ : Finset (Fin L))) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [S]
      congr 1
      ext p; simp
    rw [h1]
    calc _ ≤ (univ : Finset (Fin N' × Fin (2 ^ 14))).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = N' * 2 ^ 14 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hd := HasCost.direct _ (fun i => (S i).card) (fun i => by
    have heq : (fun y : Fin N' → ZMod 2 =>
        transp (fun z : Fin L → ZMod 2 => fun k : Fin N' => mixVal (2 ^ 14) z (W k)) y i) =
        ∑ p ∈ S i, (fun y : Fin N' → ZMod 2 => y p.1) := by
      funext y
      rw [transp_mix_eq]
      simp [S, Finset.sum_apply]
    rw [heq]
    exact treecost_sum _ _ fun p _ => TreeCost.base _ ⟨p.1, rfl⟩)
  exact HasCost.weaken hd hsum

end DenseMcsp
