/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMStreamStage
import SuperlinearMcsp.VMReduction

/-!
# Space and time for the shared-stream stage at the diagonal length
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.StreamStage

open WordBlock VM Code ProgramISA WordRead Accounting Weighted WeightedForest SharedStreams
open LaterScale PrimeScale VerifierSize LayoutFit
open Control (Format)
open scoped Classical

variable {a k pc base H₀ H c d : ℕ} {w : Wiring} {f : Format}

theorem packet_bound {p : Packet} (hp : p ∈ w.shared) :
    packetStreamLength f.positions p ≤ Timeout.storedWords w f k * wordWidth k := by
  apply (Timeout.blocks_cover k (packetStreamLength f.positions p)).trans
  apply Nat.mul_le_mul_right
  unfold Timeout.storedWords
  apply List.le_sum_of_mem
  exact List.mem_map_of_mem (f := fun q ↦ Timeout.blocks k (packetStreamLength f.positions q)) hp

theorem cost_bound (d : ℕ) (hw : Forest.Ready w f H) (hd : f.d = d)
    (rule : Evaluator.Rule) (k : ℕ) :
    cost k w f ≤ (20+30*d)*Timeout.units rule w f H k (U H) + 20 := by
  let t := Timeout.units rule w f H k (U H)
  have hc : w.groups.length ≤ t := by
    have hg : w.groups.length ≤ w.groups.length * U H :=
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    unfold t Timeout.units
    omega
  have hs : w.shared.length ≤ d * t := by
    rw [mul_comm]
    exact (Timeout.shared_count hw).trans (hd ▸ Nat.mul_le_mul_right _ hc)
  have he : Timeout.storedWords w f k ≤ t := by unfold t Timeout.units; omega
  change _ ≤ (20+30*d)*t + 20
  rw [add_mul,mul_assoc]
  unfold cost
  omega

/-- All scratch addresses up to twice the unscaled time bound fit in the
lower address space. The same holds for a stream length measured in bits. -/
theorem room (h : 4 ≤ H) (hr : 2*index H₀ H+1 ≤ H) :
    2 * (Q H₀ H * 2^H) ≤ half (wordSize H) ∧
    Q H₀ H * 2^H * wordSize H < 2 ^ wordSize H := by
  have ha : 8 * H ≤ wordSize H := (rounded (by omega : 2 ≤ H)).2.1
  have hb : wordSize H < 16 * H := (rounded (by omega : 2 ≤ H)).2.2
  have hc : Q H₀ H * 2^H = 2 ^ (index H₀ H + H) := (pow_add _ _ _).symm
  rw [hc]
  constructor
  · rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega : index H₀ H + H + 1 ≤ wordSize H - 1)
  · have hs : wordSize H < 2^(4+H) := by
      rw [pow_add]
      exact hb.trans_le (Nat.mul_le_mul_left 16 (Nat.lt_two_pow_self.le))
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hs (Nat.two_pow_pos _))
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

structure Budget (H₀ H d : ℕ) (w : Wiring) : Prop where
  large : 4 ≤ wordSize H
  ready : Forest.Ready w (format H d) H
  wordLength : ∀ p ∈ w.shared, packetStreamLength (format H d).positions p < 2 ^ wordSize H
  memory : ∀ base ≤ Q H₀ H * 2^H,
    stop base (wordIndex H) w (format H d) ≤ half (wordSize H)
  time : 4 * cost (wordIndex H) w (format H d) ≤ instructionLimit H₀ H

theorem eventual (fixed : FirstScale.Fixed H₀) (c d : ℕ) :
    ∃ M, ∀ H, M ≤ H → ∀ w, Size H₀ H d c w → Budget H₀ H d w := by
  obtain ⟨N,hN⟩ := LayoutFit.ready c
  obtain ⟨M,hM⟩ := LayoutFit.timed fixed c d 0 (8192*(20+30*d))
  obtain ⟨L,hL⟩ := LaterScale.eventual fixed (le_refl 8) (le_refl 1)
  refine ⟨N+M+L+18,?_⟩
  intro H hh w hw
  have hH : 18 ≤ H := by omega
  have ready := hN H (by omega) _ _ _ hw
  let rule : Evaluator.Rule := ⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ false⟩
  have ht := hM H (by omega) w hw rule
  rw [pow_zero,mul_one,mul_assoc] at ht
  have hq : 2^18 ≤ Q H₀ H * 2^H :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hH).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hc := cost_bound d ready rfl rule (wordIndex H)
  have tc : 4 * cost (wordIndex H) w (format H d) ≤ instructionLimit H₀ H := by
    unfold instructionLimit
    omega
  obtain ⟨hr,hl⟩ := room (by omega : 4 ≤ H) (hL H (by omega)).room
  have ha : 8 * H ≤ wordSize H := (rounded (by omega : 2 ≤ H)).2.1
  refine ⟨by omega,ready,?_,?_,tc⟩
  · intro p hp
    apply lt_of_le_of_lt (packet_bound (f := format H d) (k := wordIndex H) hp)
    apply lt_of_le_of_lt _ hl
    apply Nat.mul_le_mul_right
    unfold instructionLimit cost at tc
    omega
  · intro base hb
    unfold instructionLimit cost at tc
    unfold stop buf ptr
    omega

end SuperlinearMcsp.WordBlock.VM.StreamStage
