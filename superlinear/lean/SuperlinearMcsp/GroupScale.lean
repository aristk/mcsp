/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.GroupFamily
import SuperlinearMcsp.Trigger

/-!
# Exact degree and index schedule for one grouping

After the step, any slots returning to the very same position are
absorbed. The positive remaining index length supplies a nonzero mask
for the resulting empty slots.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}

open Trigger

def groupBits (t : ℕ) := 3 + 3*t

theorem group_size (t : ℕ) : groupFactor (2^t) = 2^groupBits t := by
  rw [groupFactor_eq,groupBits,pow_add,Nat.mul_comm 3 t,pow_mul]
  rfl

theorem group_degree (t : ℕ) : nextDegree (2^t) = 2^(3+4*t) := by
  rw [nextDegree_eq,pow_add,Nat.mul_comm 4 t,pow_mul]
  rfl

theorem group_card [Fintype V] (hp : p = g + groupBits t) :
    Fintype.card (Group p V) = Fintype.card (Group g V) * 2^groupBits t := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hp,pow_add]
  exact Nat.mul_right_comm _ _ _

theorem mask_exists (hg : 0 < g) : ∃ r : Word g, r ≠ 0 :=
  ⟨⟨1,Nat.one_lt_pow hg.ne' (by decide)⟩,fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)⟩

theorem rho_nonneg : 0 ≤ Price.rho := by rw [Price.parameters.2.2.2.2]; norm_num

variable [Fintype V] [Fintype E] [CommSemiring R] {v : ℕ}

theorem one_group (A : Family R V E p (2^t)) (h : p = g + groupBits t) (hg : 0 < g)
    (ht : 2 ≤ t) (hv : 24 ≤ v) (hv' : v ≤ 131072) (protocol : PairProtocol R v)
    {m : ℕ} {b : ℝ} (hm : A.Bound m) (hb : A.EnergyBound b) :
    ∃ B : Family R V (StepBase V E (2^t)) g (2^(3+4*t)),
      B.value = A.value ∧ B.count ≤ A.count * 2^groupBits t ∧
      B.Bound (2^groupBits t * m) ∧ B.Open ∧
      B.EnergyBound (Price.rho * b + addition (2^t) * (A.positions:ℝ)^Price.beta) := by
  obtain ⟨r,hr⟩ := mask_exists (by omega : 0 < p)
  obtain ⟨s,hs⟩ := mask_exists hg
  have he : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
  have hn : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hq : p = (g+t) + samples (t+1) := by unfold groupBits at h; unfold samples; omega
  have ht' : 2^(t+1) = 2 * 2^t := pow_succ' _ _
  obtain ⟨B,hB,hc,hw,hb'⟩ := (A.absorb r).group_exists (g := g) (t := t)
    rfl rfl v he (A.absorb_open hr) hq ht' hn hv hv' protocol (A.absorb_bound r hm)
    (A.absorb_energy r hb)
  rw [← group_degree,← group_size]
  refine ⟨B.absorb s,(B.absorb_value s).trans (hB.trans (A.absorb_value r)),hc,?_,
    B.absorb_open hs,B.absorb_energy s hb'⟩
  exact B.absorb_bound s hw

end SuperlinearMcsp.RegularNetwork.Family
