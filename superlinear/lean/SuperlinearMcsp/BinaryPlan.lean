/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.IndexLanguage

/-!
# A sum over all binary pair choices, with no validity checks on labels or layouts
-/

noncomputable section

namespace SuperlinearMcsp.IndexLanguage

open PreparedInput LaterScale LayoutFit WordRead Accounting VerifierGraph
open scoped Classical

variable {H₀ H M d c : ℕ} {G : Repeated H₀ H}

/-- Only the M actual decisions are used to index the summands. -/
structure Binary (d c M : ℕ) (G : Repeated H₀ H) where
  kernel : Weighted.Kernel 2
  wiring : Bits → (Fin M → Bool) → Wiring
  bound : M ≤ P H₀ H
  size : ∀ D z, Size H₀ H d c (wiring D z)
  value : ∀ D, G.eval D =
    ∑ z, WeightedForest.direct kernel (format H d) (wiring D z)

namespace Binary

/-- Extending by fixed zeros only serves the older interface with P bits. -/
def pad {n : ℕ} (h : M ≤ n) : ListCode (Fin M → Bool) n where
  put z := List.ofFn z ++ List.replicate (n - M) false
  width _ := by simp [Nat.add_sub_of_le h]
  unique := by
    intro x y he
    exact List.ofFn_injective (List.append_cancel_right he)

variable (B : Binary d c M G)

def entry : Entry where
  kernel := B.kernel
  parse D z := ((pad B.bound).read z).map (B.wiring D)

@[simp] theorem parse_pad (D : Bits) (z : Fin M → Bool) :
    B.entry.parse D ((pad B.bound).put z) = some (B.wiring D z) := by
  simp [entry]

theorem sum (D : Bits) (F : Wiring → ZMod 2) :
    Weighted.sumPrivate (P H₀ H) (fun z ↦ ((B.entry.parse D z).map F).getD 0) =
      ∑ z, F (B.wiring D z) := by
  simp only [entry,Option.map_map]
  exact ListCode.weight (pad B.bound) (F ∘ B.wiring D)

theorem encodes : Encodes d c B.entry G where
  size D _ _ h := by
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact B.size D z
  value D := (B.value D).trans (B.sum D (WeightedForest.direct B.kernel (format H d))).symm

end Binary

end SuperlinearMcsp.IndexLanguage
