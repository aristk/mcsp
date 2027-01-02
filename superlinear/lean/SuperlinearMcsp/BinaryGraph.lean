/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BinaryPlan
import SuperlinearMcsp.DegreeCodedRestore

/-!
# The compressed graph as an unrestricted sum over a fixed binary cube
-/

noncomputable section

namespace SuperlinearMcsp.FinalLayer

open PreparedInput LaterScale LayoutFit WordRead Accounting VerifierGraph
open RegularNetwork.Family IndexLanguage GraphPackets
open scoped Classical

variable {H₀ H M d c : ℕ} {G : Repeated H₀ H}

/-- Reindex the entire equality, not just its number of summands. -/
theorem WithTape.binary (h : WithTape G c) :
    ∃ M, Nonempty (Binary (ports H₀) (c + ports H₀) M G) := by
  obtain ⟨B,L,r,he,M,hm,⟨e⟩⟩ := h
  refine ⟨M, ⟨⟨kernel r.code (j H) r.table,
    fun D z ↦ termWiring B.sums (row_bits H₀ H) r D (e.symm z),
    by omega,fun D z ↦ fit B r he D (e.symm z),?_⟩⟩⟩
  intro D
  rw [← B.exactValue,RegularNetwork.Family.value,Finset.sum_apply]
  refine Fintype.sum_equiv e _ _ fun i ↦ ?_
  rw [e.symm_apply_apply]
  exact (term_value B.sums (row_bits H₀ H) r D i).symm

/-- Both the degree-restoration rule and the two-wire identity are instantiated. -/
theorem binary_graph (f : FirstScale.Fixed H₀) :
    ∃ c N : ℕ, ∀ H, N ≤ H → ∀ G : Repeated H₀ H, ∃ M,
      Nonempty (Binary (ports H₀) c M G) := by
  obtain ⟨J,K,hR⟩ := DegreeCodedRestore.codedRestore H₀ f
  obtain ⟨c,N,_,h⟩ := tapes f hR SignedPacking.blockV_lower SignedPacking.blockV_upper
    (SignedPacking.protocol (ZMod 2))
  exact ⟨c+ports H₀,N,fun H hH G ↦ (h H hH G).binary⟩

end SuperlinearMcsp.FinalLayer
