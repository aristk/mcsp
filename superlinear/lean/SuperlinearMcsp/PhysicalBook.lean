/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.RestoredGraph

/-!
# Degree restoration directly from a feasible first test

No edge set or expansion hypothesis is supplied to the theorem. The
circuit yields the graph for both uniform legs and the finite construction
in the appendix yields the 48 permutations.
-/

noncomputable section

namespace SuperlinearMcsp.Flow

open ShiftLeg RouterIndex FactorNet Finset Templates PaddedRouting Price
open scoped Classical

variable {a j B : ℕ} {hp : 2^j ≤ a+j}

set_option synthInstance.maxSize 3072
set_option maxRecDepth 4096

structure PhysicalBook (hp : 2^j ≤ a+j) (B : ℕ) where
  shiftNet : Realization hp B
  π : Fin 48 → Equiv.Perm (Site a j)
  schedules : Book π
  M : ℕ
  counts : (l : Grid (Site a j)) →
    Site a j × Site a j → Option (labels (schedules l)) → ℕ
  spreads : Spreads π
  restores : Restores shiftNet.net.E B schedules M counts
  routing : ∀ d : Site a j × Site a j → ℕ, ∃ (l : Grid (Site a j)) (n : ℕ)
    (c : Diagram shiftNet.net.E (schedules l) (counts l) n d),
    n ≤ univ.sup' univ_nonempty d ∧
    Correct hp (routerWeight shiftNet.test) c ∧
    Templates.energy beta (capacity shiftNet.net.E (schedules l) (counts l) n) ≤
      2 ^ 100 * B * matrixRate (Site a j) * Templates.energy beta d +
        2 * rate (Site a j) B * M ^ beta * ↑(Fintype.card (Site a j) ^ 2 : ℕ)

theorem from_feasible (hb : 1 ≤ B) (hp : 2^j ≤ a+j) (hh : a+j ≤ 2*2^j)
    (ht : Enumeration.Feasible (Router.inputs (a+j)) (Router.width (a+j)*B)
      (Router.check (a+j))) : Nonempty (PhysicalBook hp B) := by
  obtain ⟨b⟩ := realize hb hp hh ht
  have he : (Fintype.card b.net.E : ℝ) ≤
      2^11 * (B : ℝ) * Fintype.card (Site a j) := by
    exact_mod_cast (show Fintype.card b.net.E ≤ 2^11 * B * Fintype.card (Site a j) from b.edges)
  obtain ⟨π,s,M,q,hπ,hr,hc⟩ := restored_with_graph (by exact_mod_cast hb) he hp b.exact
  exact ⟨⟨b,π,s,M,q,hπ,hr,hc⟩⟩

namespace PhysicalBook

variable (b : PhysicalBook hp B)

abbrev wires := PhysicalEdges b.shiftNet

def position := fixedGraph b.shiftNet b.π

theorem degree (hb : 1 ≤ B) (v : Site a j) :
    endsAt b.position v + 1 < 2^16 * B := by
  have := degree_room b.shiftNet hb b.π v
  unfold position
  omega

end PhysicalBook

end SuperlinearMcsp.Flow
