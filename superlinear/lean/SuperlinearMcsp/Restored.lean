/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Restoration
import SuperlinearMcsp.Transport

/-!
# An integer library and its summed boundary value

The input is an exact word-routing test and a budget for one copy of its
two-test shift network. The ordinary edges belong to two copies of the
same multigraph. Only their orientations and the choice of template vary.
The cost counts one complete set of shifts per lane on each uniform leg.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open ShiftLeg Templates PaddedRouting Price Finset
open scoped Classical

variable {V U : Type*} [Fintype V] {τ : Fin 48 → Equiv.Perm V}
  {w : V × V → ℝ}

abbrev graphOf {a : V → ℝ} (t : Allocation τ a) := orient (permGraph τ) t.current

def capacity [Nonempty V] (U : Type*) (s : Schedule τ w) (q : V × V → Option (labels s) → ℕ)
    (n : ℕ) (e : Slot (Fin 48 × V) U) :=
  bits (slots U s) e q * n

abbrev Diagram [Nonempty V] (U : Type*) (s : Schedule τ w) (q : V × V → Option (labels s) → ℕ)
    (n : ℕ) (d : V × V → ℕ) :=
  Connections (graphOf s.left) (graphOf s.right) d (capacity U s q n) (Channel q n)

variable {a j : ℕ} {R T : Type*} [CommSemiring R] [Fintype T] [Fintype U]
  {B : ℝ} {π : Fin 48 → Equiv.Perm (Site a j)}

set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

/-- All assignments are provided by one finite book. In particular no graph
or denominator is chosen after seeing the integer demands. -/
theorem restored (hπ : Spreads π) (hB : 1 ≤ B)
    (hu : (Fintype.card U : ℝ) ≤ 2 ^ 11 * B * Fintype.card (Site a j))
    (hp : 2 ^ j ≤ a + j) {F : Router.Instance (a + j) → T → R} (hf : Exact F) :
    ∃ (s : Book π) (M : ℕ)
      (q : (l : Grid (Site a j)) → Site a j × Site a j → Option (labels (s l)) → ℕ),
      Restores U B s M q ∧
      ∀ d : Site a j × Site a j → ℕ, ∃ (l : Grid (Site a j)) (n : ℕ)
        (c : Diagram U (s l) (q l) n d),
        n ≤ univ.sup' univ_nonempty d ∧
        Correct hp F c ∧
        Templates.energy beta (capacity U (s l) (q l) n) ≤
          2 ^ 100 * B * matrixRate (Site a j) * Templates.energy beta d +
            2 * rate (Site a j) B * M ^ beta * ↑(Fintype.card (Site a j) ^ 2 : ℕ) := by
  obtain ⟨s, M, q, hs⟩ := restoration hπ hB hu
  refine ⟨s, M, q, hs, ?_⟩
  intro d
  obtain ⟨l, n, hn, hcap, he⟩ := hs.2.2.2 d
  obtain ⟨c⟩ := connections U (s l).left.paths (s l).right.paths hcap
  exact ⟨l, n, c, hn, simultaneous_exact hp hf c, he⟩

end SuperlinearMcsp.Flow
