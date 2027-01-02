/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Expansion
import SuperlinearMcsp.Restored

/-!
# Choosing the expanding graph before fixing any demands

Relabel the permutations from the finite counting argument on the
physical positions used by the two-test shifts. Parallel edges and
loops retain their indexing.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open ShiftLeg Templates PaddedRouting Price Finset
open scoped Classical

theorem exists_spreading (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ π : Fin 48 → Equiv.Perm V, Spreads π := by
  by_cases hn : 2 ≤ Fintype.card V
  · obtain ⟨t,ht⟩ := Expansion.exists_permutations _ hn
    let e := Fintype.equivFin V
    let π (j : Fin 48) := e.trans ((t j).trans e.symm)
    refine ⟨π, fun s hs ↦ ?_⟩
    have hh := ht (s.map e.toEmbedding) (by rwa [card_map])
    rw [card_map] at hh
    refine hh.trans (Nat.mul_le_mul_left _ (sum_le_sum fun j _ ↦ ?_))
    rw [filter_map, card_map]
    simp only [mem_map_equiv, Equiv.coe_toEmbedding, π, Equiv.trans_apply]
    exact le_rfl
  · refine ⟨fun _ ↦ Equiv.refl _,fun s hs ↦ ?_⟩
    omega

variable {a j : ℕ} {R T U : Type*} [CommSemiring R] [Fintype T] [Fintype U]
  {B : ℝ}

set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

theorem restored_with_graph (hB : 1 ≤ B)
    (hu : (Fintype.card U : ℝ) ≤ 2 ^ 11 * B * Fintype.card (Site a j))
    (hp : 2 ^ j ≤ a + j) {F : Router.Instance (a + j) → T → R} (hf : Exact F) :
    ∃ (π : Fin 48 → Equiv.Perm (Site a j)) (s : Book π) (M : ℕ)
      (q : (l : Grid (Site a j)) → Site a j × Site a j → Option (labels (s l)) → ℕ),
      Spreads π ∧ Restores U B s M q ∧
      ∀ d : Site a j × Site a j → ℕ, ∃ (l : Grid (Site a j)) (n : ℕ)
        (c : Diagram U (s l) (q l) n d),
        n ≤ univ.sup' univ_nonempty d ∧
        Correct hp F c ∧
        Templates.energy beta (capacity U (s l) (q l) n) ≤
          2 ^ 100 * B * matrixRate (Site a j) * Templates.energy beta d +
            2 * rate (Site a j) B * M ^ beta * ↑(Fintype.card (Site a j) ^ 2 : ℕ) := by
  obtain ⟨π,hπ⟩ := exists_spreading (Site a j)
  obtain ⟨s,M,q,h⟩ := restored hπ hB hu hp hf
  exact ⟨π,s,M,q,hπ,h⟩

end SuperlinearMcsp.Flow
