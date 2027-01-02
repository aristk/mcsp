/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BlockPlan
import SuperlinearMcsp.GraphReduction

/-!
# A common language for short graph images, without a time bound on decoding
-/

noncomputable section

namespace SuperlinearMcsp.IndexLanguage

open PreparedInput LaterScale LayoutFit WordRead Accounting VerifierGraph
open scoped Classical

variable {H₀ H d c : ℕ}

structure Entry where
  kernel : Weighted.Kernel 2
  parse : Bits → Bits → Option Wiring

/-- All plan-dependent term codes have exactly P bits. Shorter codes
can be padded canonically. An invalid code returns no wiring. -/
structure Encodes (d c : ℕ) (u : Entry) (G : Repeated H₀ H) : Prop where
  size : ∀ x a w, u.parse x a = some w → Size H₀ H d c w
  value : ∀ x, G.eval x =
    WeightedForest.network u.kernel (format H d) (P H₀ H) (u.parse x)

def Available (H₀ H d c : ℕ) :=
  ∀ G : Repeated H₀ H, ∃ u : Entry, Encodes d c u G

theorem Encodes.transfer {G G' : Repeated H₀ H} {u : Entry} (h : Encodes d c u G)
    (he : G.eval = G'.eval) : Encodes d c u G' where
  size := h.size
  value x := (congrFun he.symm x).trans (h.value x)

theorem index (hh : 4 ≤ H) (hi : LaterScale.index H₀ H ≤ H) (hc : 64 ≤ c)
    (h : Available H₀ H d c) :
    ∃ l : Language, (∀ v, l.width v = P H₀ H) ∧ Compresses H₀ H d c l := by
  let f := BlockImage.plan hh hi
  have pick (v : Bits) : ∃ t : Option Entry,
      ∀ G : Repeated H₀ H, f G = v → ∃ u, t = some u ∧ Encodes d c u G := by
    by_cases hz : ∃ G, f G = v
    · obtain ⟨G,hG⟩ := hz
      obtain ⟨u,hu⟩ := h G
      exact ⟨some u,fun G' hG' ↦
        ⟨u,rfl,hu.transfer (BlockImage.same hh hi (hG.trans hG'.symm))⟩⟩
    · exact ⟨none, fun G hG ↦ (hz ⟨G,hG⟩).elim⟩
  choose t ht using pick
  let l : Language := ⟨fun _ ↦ P H₀ H,fun v x a ↦ (t v).bind (fun u ↦ u.parse x a)⟩
  refine ⟨l,fun _ ↦ rfl,?_⟩
  intro G
  obtain ⟨u,hu,he⟩ := ht (f G) G rfl
  let z : Description := ⟨f G,u.kernel⟩
  have hp (x) : l.parse z.plan x = u.parse x := by
    funext a
    change (t (f G)).bind _ = _
    rw [hu]
    rfl
  refine ⟨z,⟨?_,?_⟩,?_⟩
  · exact (BlockImage.small hh hi G).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ hc))))
  · intro a _ w hw
    rw [hp] at hw
    exact he.size _ _ _ hw
  · intro x _
    rw [hp]
    exact he.value x

def language (H₀ H d c : ℕ) : Language :=
  if h : ∃ l : Language, (∀ v, l.width v = P H₀ H) ∧ Compresses H₀ H d c l
  then h.choose else ⟨fun _ ↦ P H₀ H,fun _ _ _ ↦ none⟩

theorem width (H₀ H d c : ℕ) (x : Bits) : (language H₀ H d c).width x = P H₀ H := by
  unfold language
  split
  · next h => exact h.choose_spec.1 x
  · rfl

end SuperlinearMcsp.IndexLanguage
