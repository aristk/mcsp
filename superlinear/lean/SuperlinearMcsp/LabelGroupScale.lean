/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GroupingCharge
import SuperlinearMcsp.GroupLabels

/-!
# Size accounting at a single power-of-two grouping
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open GraphPackets WordRead LocalChart
open scoped Classical

variable {V E F L M : Type} {p q n g t d D k m v b s l a T : ℕ}

open Trigger

variable [Fintype V] [Fintype E]

theorem one_labeled (A : Family (Inputs m) V E p (2^t)) (h : p = g + groupBits t)
    (hg : 0 < g) (ht : 2 ≤ t) (hv : 24 ≤ v) (hv' : v ≤ 131072) (P : PairProtocol (ZMod m) v)
    {e : ℝ} (hl : A.Bound l) (hb : A.EnergyBound e) (hr : A.Labels s a T)
    (hw : 2 ^ groupBits t * l < 2 ^ b) (ha : 2 ^ groupBits t * a < 2 ^ b) :
    ∃ B : Family (Inputs m) V (StepBase V E (2^t)) g (2^(3+4*t)),
      B.value = A.value ∧ B.count ≤ A.count * 2^groupBits t ∧
      B.Bound (2^groupBits t * l) ∧ B.Open ∧
      B.EnergyBound (Price.rho * e + addition (2^t) * (A.positions:ℝ)^Price.beta) ∧
      B.Labels (2^groupBits t*s + expense (2^t) 1 * (b+1)) (2^groupBits t*a) T ∧
      Extends B.Term B.positions A.Term A.positions := by
  obtain ⟨r,hrr⟩ := mask_exists (by omega : 0 < p)
  obtain ⟨z,hz⟩ := mask_exists hg
  have he : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
  have hn : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hq : p = (g+t) + samples (t+1) := by unfold groupBits at h; unfold samples; omega
  have ht' : 2^(t+1) = 2 * 2^t := pow_succ' _ _
  have hw₀ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hw
  have ha₀ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) ha
  have hs := hr.absorb r (b := b) (fun i j ↦ lt_of_le_of_lt (hl i j) hw₀)
  obtain ⟨B,hB,hc,hB',hb',hr',hterm⟩ := (A.absorb r).labeled_group (g := g) (t := t)
    rfl rfl P he (A.absorb_open hrr) hq ht' hn hv hv' (A.absorb_bound r hl)
    (A.absorb_energy r hb) hs hw₀ ha₀
  rw [← group_degree,← group_size]
  rw [← group_size] at hw
  refine ⟨B.absorb z,(B.absorb_value z).trans (hB.trans (A.absorb_value r)),hc,
    B.absorb_bound z hB',B.absorb_open hz,B.absorb_energy z hb',?_,hterm⟩
  exact (hr'.absorb z (b := b) (fun i j ↦ lt_of_le_of_lt (hB' i j) hw)).mono
    (step_charge _ _ _) le_rfl le_rfl

end SuperlinearMcsp.RegularNetwork.Family
