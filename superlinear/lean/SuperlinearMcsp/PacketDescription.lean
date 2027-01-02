/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.PacketFit

/-!
# From a locally labelled final graph to the prepared input

Only the parsing of the outer term remains specific to the plan.
The table is built once, and the same shifts, labels and widths are used
when the external string contains the plan itself.
-/

noncomputable section

namespace SuperlinearMcsp.FinalLayer

open RegularNetwork hiding copies
open RegularNetwork.Family InitialBundles PreparedInput LaterScale Trigger
open scoped Classical

variable {H₀ H J₀ c v : ℕ}

open GraphPackets LayoutFit

variable {G : Repeated H₀ H} (B : Output G c)
variable {L : Type} (r : Rules B.sums L (U H))

def describe (plan : WordRead.Bits) : Description :=
  ⟨plan,kernel r.code (j H) r.table⟩

structure Reads (l : Language) (plan : WordRead.Bits) : Prop where
  length : plan.length ≤ PreparedInput.charge H₀ H (c + ports H₀)
  indexed : ∃ a : ListCode B.sums.Term (l.width plan),
    ∀ x, l.parse plan x = parse B.sums (row_bits H₀ H) r a x

variable {l : Language} {plan : WordRead.Bits}

theorem correct (hr : External B r) (ha : Reads B r l plan) :
    Valid H₀ H (ports H₀) (c + ports H₀) l (describe B r plan) ∧
      Represents (ports H₀) l (describe B r plan) G := by
  obtain ⟨a,he⟩ := ha.indexed
  refine ⟨⟨ha.length,?_⟩,?_⟩
  · intro z _ w hw
    have hh : parse B.sums (row_bits H₀ H) r a (data H₀ H (ports H₀) (describe B r plan)) z =
        some w := by rw [← he]; exact hw
    obtain ⟨i,_,rfl⟩ := parsed _ _ _ a _ z w hh
    exact fit B r hr _ i
  · intro x _
    change G.eval x = WeightedForest.network _ (format H (ports H₀))
      (l.width plan) (l.parse plan x)
    rw [he]
    exact (congrFun B.exactValue x).symm.trans
      (network B.sums (row_bits H₀ H) r a x).symm

def Described (H₀ H c : ℕ) (l : Language) : Prop :=
  ∀ G : Repeated H₀ H, ∃ (B : Output G c) (L : Type) (r : Rules B.sums L (U H))
    (plan : WordRead.Bits), External B r ∧ Reads B r l plan

theorem compresses (h : Described H₀ H c l) :
    Compresses H₀ H (ports H₀) (c + ports H₀) l := by
  intro G
  obtain ⟨B,L,r,plan,hr,ha⟩ := h G
  exact ⟨describe B r plan,correct B r hr ha⟩

end SuperlinearMcsp.FinalLayer
