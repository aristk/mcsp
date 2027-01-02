/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Filler
import SuperlinearMcsp.BinaryRelation
import SuperlinearMcsp.RoutingValue

noncomputable section

namespace SuperlinearMcsp.AppB

open Finset
open scoped Classical

set_option exponentiation.threshold 300

def fillerSupport {N n F : ℕ} (idx : Fin N ≃ Filler.Bits n) (h w b : ℕ) (f : Filler.Bits F) :
    Finset (Splice.Pair (BatchRows.X h w)) :=
  Finset.univ.filter fun z ↦ BinaryRelation.join z ∈ Filler.allowed idx (2 ^ h * w) b f

@[simp] theorem mem_fillerSupport {N n F : ℕ} (idx : Fin N ≃ Filler.Bits n)
    (h w b : ℕ) (f : Filler.Bits F) (z : Splice.Pair (BatchRows.X h w)) :
    z ∈ fillerSupport idx h w b f ↔
      Research.B2.MCSP (Filler.table idx (2 ^ h * w) f (BinaryRelation.join z)) b := by
  simp [fillerSupport, Filler.allowed]

theorem fillerSupport_contains {N n F a b h w : ℕ} (idx : Fin N ≃ Filler.Bits n)
    (hab : a ≤ b) (hlow : Filler.LowOnPermutations idx (2 ^ h) w F a) (f : Filler.Bits F) :
    Records.Contains (BinaryRelation.layout (2 ^ h) w) (fillerSupport idx h w b f) := by
  intro p hp z hz
  rw [mem_fillerSupport]
  have h_perm := BinaryRelation.permuted hp hz
  have ha := hlow f (BinaryRelation.join z) h_perm
  rcases ha with ⟨c, h1, h2⟩
  use c
  exact ⟨h1, h2.trans hab⟩

theorem fillerSupport_card_le {N n F b h w : ℕ} (idx : Fin N ≃ Filler.Bits n)
    (f : Filler.Bits F) :
    (fillerSupport idx h w b f).card ≤ (Filler.allowed idx (2 ^ h * w) b f).card := by
  apply card_le_card_of_injOn BinaryRelation.join
  · intro z hz
    exact (mem_filter.mp hz).2
  · exact BinaryRelation.join_injective.injOn

theorem weighted_routing_from_filler {N n F a b h w : ℕ} (idx : Fin N ≃ Filler.Bits n)
    (hh : 256 ≤ h) (hw : 2 ^ 267 * h ≤ w)
    (hroom : 2 ^ h * w + F + 2 ^ h * w ≤ N)
    (hn : 0 < n) (hl : n + 2 ≤ b) (h₀ : 7 ≤ b) (hcap : b * n ≤ 2 ^ n) (hab : a ≤ b)
    (hvol : b * n + 8 * b ≤ F + (2 ^ h * w + Neighbors.allowance (2 ^ h * w)))
    (hlow : Filler.LowOnPermutations idx (2 ^ h) w F a) :
    ∃ (f : Filler.Bits F) (s : RoutingValue.Lists h w),
      (fillerSupport idx h w b f).card ≤
        2 ^ (2 ^ h * w) * 2 ^ Neighbors.allowance (2 ^ h * w) ∧
      BatchRows.AllWeights (fillerSupport idx h w b f)
        (fun _ _ W ↦ RoutingValue.Correct hh hw s W) := by
  obtain ⟨f, hf⟩ := Filler.choose_counted idx hroom hn hl h₀ hcap hvol
  let S := fillerSupport idx h w b f
  have hS_card : S.card ≤ 2 ^ (2 ^ h * w) * 2 ^ Neighbors.allowance (2 ^ h * w) := by
    calc S.card ≤ (Filler.allowed idx (2 ^ h * w) b f).card := fillerSupport_card_le idx f
    _ ≤ 2 ^ (2 ^ h * w + Neighbors.allowance (2 ^ h * w)) := hf
    _ = 2 ^ (2 ^ h * w) * 2 ^ Neighbors.allowance (2 ^ h * w) := pow_add _ _ _
  have hS_contains := fillerSupport_contains idx hab hlow f
  obtain ⟨s, hs⟩ := RoutingValue.from_support hh hw hS_contains hS_card
  exact ⟨f, s, hS_card, hs⟩

theorem weighted_routing_apply {N n F b h w p : ℕ} [Fact p.Prime]
    (idx : Fin N ≃ Filler.Bits n)
    (hh : 256 ≤ h) (hw : 2 ^ 267 * h ≤ w)
    (f : Filler.Bits F) (s : RoutingValue.Lists h w)
    (hws : BatchRows.AllWeights (fillerSupport idx h w b f) (fun _ _ W ↦ RoutingValue.Correct hh hw s W))
    (W : Splice.Pair (BatchRows.X h w) → ZMod p)
    (hw1 : ∀ z, Filler.Permuted (2 ^ h) w (BinaryRelation.join z) → W z = 1)
    (hw0 : ∀ z, z ∉ fillerSupport idx h w b f → W z = 0) :
    RoutingValue.Correct hh hw s W := by
  refine hws (ZMod p) W ?_ ?_
  · intro v hv
    by_contra hnv
    exact hv (hw0 v hnv)
  · intro p_perm hp v hz
    exact hw1 v (BinaryRelation.permuted hp hz)

end SuperlinearMcsp.AppB
