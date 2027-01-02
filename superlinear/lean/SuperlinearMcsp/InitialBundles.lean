/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.BundleGraph
import SuperlinearMcsp.AbsorbLoops
import SuperlinearMcsp.PreparedInput

/-!
# Starting the iteration with the verifier graph

The starting graph has exactly the required number of positions and
the degree selected at the first length. Its shape and initial widths
work for all inputs simultaneously.
-/

noncomputable section

namespace SuperlinearMcsp.InitialBundles

open RegularNetwork Router LaterScale PreparedInput
open scoped Classical

variable {H₀ H : ℕ}

def degree (H₀ : ℕ) := 2 ^ FirstScale.initial H₀
def high (H₀ H : ℕ) := used H₀ H + copies H

theorem digits (H₀ H : ℕ) : index H₀ H = high H₀ H + low H := by
  unfold index high
  omega

theorem high_pos (H₀ H : ℕ) : 0 < high H₀ H := by
  unfold high copies
  omega

theorem degree_large (H₀ : ℕ) : 3 ≤ degree H₀ := by
  rw [degree,FirstScale.degree_eq]
  have := FirstScale.factor_pos H₀
  omega

theorem degree_even (H₀ : ℕ) : 2 ∣ degree H₀ := by
  rw [degree,FirstScale.degree_eq]
  exact dvd_mul_of_dvd_left (by decide) _

def toggle (H₀ H : ℕ) : Word (high H₀ H) :=
  ⟨1, Nat.one_lt_pow (high_pos H₀ H).ne' (by decide)⟩

theorem toggle_ne (H₀ H : ℕ) : toggle H₀ H ≠ 0 :=
  fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)

variable (G : Repeated H₀ H)

structure Start where
  extra : ℕ
  layout : PortPadding.Ports (d := degree H₀) G.block extra
  correct : PortPadding.Agrees G.block (degree_large H₀) layout

theorem initial : Nonempty (Start G) := by
  obtain ⟨n,t,ht⟩ := PortPadding.exists_ports G.block (degree_large H₀) (degree_even H₀)
  exact ⟨n,t,ht⟩

namespace Start

variable {G} (B : Start G)

abbrev Edge := (G.M ⊕ G.block.E) ⊕ Fin B.extra

def raw := BundleGraph.shape (digits H₀ H) G.shift B.layout

def graph := B.raw.residual (toggle H₀ H)

def widths : Width (high H₀ H) B.Edge := B.raw.remain (BundleGraph.length (low H))

def factors (D : WordRead.Bits) : Factor (high H₀ H) (degree H₀) G.block.V (ZMod 2) :=
  B.raw.absorb (BundleGraph.length (low H))
    (BundleGraph.factor (digits H₀ H) G.shift G.block (degree_large H₀)
      (Function.uncurry (VerifierPanel.input
        (ParityCost.prefixBits (2^index H₀ H*ScheduledRam.given H) D))))

theorem no_closed (e : B.Edge) : ¬B.graph.closed e :=
  B.raw.residual_open (toggle_ne H₀ H) e

theorem value (D : WordRead.Bits) :
    G.eval D = B.graph.eval B.widths (B.factors D) := by
  unfold VerifierGraph.Graph.eval VerifierGraph.Graph.network graph widths factors
  rw [← Shape.absorb_eval]
  exact BundleGraph.eval _ _ _ _ _ _ B.correct

theorem positions :
    Fintype.card (Word (high H₀ H) × G.block.V) = P H₀ H := by
  rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card G.block.V = _ from G.order]
  unfold P high Y Z
  rw [pow_add]
  ac_rfl

theorem width_le (e : Word (high H₀ H) × B.Edge) : B.widths e ≤ W H := by
  refine (B.raw.remain_le _ e).trans ?_
  rcases e with ⟨i,e|t⟩
  · exact le_rfl
  · exact Nat.zero_le _

theorem ends :
    Fintype.card (Word (high H₀ H) × B.Edge) * 2 = P H₀ H * degree H₀ := by
  rw [← positions (G := G),Fintype.card_prod,Fintype.card_prod,mul_assoc,B.graph.size,
    mul_assoc]

theorem total : (∑ e, B.widths e) * 2 ≤ 3 * P H₀ H * W H := by
  have hc := BundleEnds.count G.block
  have hm : 2 * (Fintype.card G.M + Fintype.card G.block.E) ≤ 3*G.block.order :=
    le_trans (Nat.le_add_left _ _) hc
  have hs : (∑ e, B.widths e) ≤
      ∑ e : Word (high H₀ H) × B.Edge, BundleGraph.length (low H) e :=
    Finset.sum_le_sum (fun e _ ↦ B.raw.remain_le _ e)
  rw [BundleGraph.length_sum] at hs
  rw [← positions (G := G),Fintype.card_prod,Fintype.card_fin]
  refine (Nat.mul_le_mul_right 2 hs).trans ?_
  calc
    _ = 2^high H₀ H * (2*(Fintype.card G.M + Fintype.card G.block.E))*W H := by
      unfold W
      ac_rfl
    _ ≤ 2^high H₀ H * (3*G.block.order)*W H :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = _ := by unfold FactorNet.Net.order; ac_rfl

end Start

end SuperlinearMcsp.InitialBundles
