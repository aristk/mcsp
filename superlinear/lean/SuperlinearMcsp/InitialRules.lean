/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleRuleSize
import SuperlinearMcsp.LoopRuleEval
import SuperlinearMcsp.InitialBundles

/-!
# An explicit record language for the initial verifier graph

The label is shared by every surviving copy of a base vertex. External
bit values are fetched separately from the table and label.
-/

noncomputable section

namespace SuperlinearMcsp.InitialBundles.Start

open RegularNetwork Router LaterScale PreparedInput GraphPackets
open scoped Classical

variable {H₀ H : ℕ} {G : Repeated H₀ H} (B : Start G)

def bits (H₀ H : ℕ) (D : WordRead.Bits) :=
  Function.uncurry (VerifierPanel.input (ℓ := index H₀ H) (H := H)
    (ParityCost.prefixBits (2^index H₀ H*ScheduledRam.given H) D))

def before : Family (WordRead.Bits → ZMod 2) G.block.V B.Edge (high H₀ H) (degree H₀) :=
  Family.single B.raw (BundleGraph.length (low H))
    (collect (fun x ↦ BundleGraph.factor (digits H₀ H) G.shift G.block
      (degree_large H₀) (bits H₀ H x)))

def early : Rules B.before (BundleRules.Label (low H)) (BundleRules.length (low H)) where
  code := Classical.choice (BundleRules.encoded _)
  table := BundleRules.rule (degree_large H₀)
  label _ y := BundleRules.label (digits H₀ H) G.shift G.block y.2
  external _ x := BundleRules.payload (digits H₀ H) (bits H₀ H x) G.block
  agrees _ x := BundleRules.agrees (digits H₀ H) G.shift (bits H₀ H x) G.block (degree_large H₀)

theorem early_width (t : B.before.Term) (e) : B.before.width t e < 2^(low H + 1) := by
  change BundleGraph.length (low H) e < _
  rw [pow_succ]
  have := Nat.two_pow_pos (low H)
  rcases e with ⟨i,e | a⟩ <;> simp only [BundleGraph.length] <;> omega

def start := B.before.absorb (toggle H₀ H)

def records := LoopRules.absorb B.before B.early (toggle H₀ H) B.early_width

theorem start_value : B.start.value = G.eval := by
  rw [start,Family.absorb_value,before,Family.single_value]
  funext x
  rw [Shape.eval_apply]
  exact (BundleGraph.eval _ _ _ _ _ _ B.correct).symm

theorem start_width : B.start.Bound (W H) := fun _ ↦ B.width_le

theorem start_local (t : B.start.Term) (x : WordRead.Bits) (a) :
    (B.records.external t x a).length ≤ 3 * W H :=
  BundleRules.payload_bound (digits H₀ H) (bits H₀ H x) G.block a

theorem start_total (t : B.start.Term) (x : WordRead.Bits) :
    ∑ a, (B.records.external t x a).length =
      Q H₀ H * (ScheduledRam.given H + index H₀ H) := by
  refine (BundleRules.payload_total (digits H₀ H) (bits H₀ H x) G.block).trans ?_
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_comm]
  rfl

end SuperlinearMcsp.InitialBundles.Start
