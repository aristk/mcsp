/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.LayerFamily
import SuperlinearMcsp.StepValue
import SuperlinearMcsp.StepWidthBound

/-!
# Grouping a sum of repeated graphs

The coloring is chosen once per prior layout. Terms select just one
translation and one placement. All arrays of choices for different
pairs share the same family of base graphs.
-/

noncomputable section

namespace SuperlinearMcsp.RegularNetwork.Family

open Router Shape Shape.Paint Color ColorCoordinates GlobalDecompose Energy
open scoped Classical

variable {V E R : Type} {p q n g t d : ℕ}


def addition (d : ℕ) := (d:ℝ)^Price.beta * perWire d

theorem addition_nonneg (d : ℕ) : 0 ≤ addition d :=
  mul_nonneg (by positivity) (perWire_nonneg d)

abbrev Decisions (g d : ℕ) (V : Type) := PairKey (Group g V) d → Bool

variable [Fintype V] [Fintype E] [CommSemiring R]

variable (A : Family R V E p d) {h : p = q + samples n}
variable (C : ∀ l, (A.graph l).Paint h) (u : q = g + t) (hd : 2^t = d)
variable (v : ℕ) (he : 2 ∣ d)
variable (F : A.Term → Decisions g d V → Factor g (nextDegree d) V R)

def grouped : Family R V (StepBase V E d) g (nextDegree d) where
  Layout := A.Layout × Omega n × Bool
  Term := A.Term × Decisions g d V
  graph x := Shape.Paint.next u hd ((A.graph x.1).upper h) he x.2.2
  which x := (A.which x.1,(C (A.which x.1)).best u hd (A.width x.1),
    ((C (A.which x.1)).stepData u hd (A.width x.1) v x.2).move)
  width x := (C (A.which x.1)).stepWidths u hd (A.width x.1) v x.2 he
  factors x := F x.1 x.2

omit [CommSemiring R] in
theorem grouped_energy (hd₀ : 4 ≤ d) (hv : 24 ≤ v) (hv' : v ≤ 131072)
    {b : ℝ} (hb : A.EnergyBound b) :
    (A.grouped C u hd v he F).EnergyBound
      (Price.rho * b + addition d * (A.positions:ℝ)^Price.beta) := by
  rintro ⟨i,z⟩
  have hn : 0 ≤ Price.rho := by rw [Price.parameters.2.2.2.2]; norm_num
  exact ((C (A.which i)).graph_shrink u hd (A.width i) v z hd₀ he hv hv').trans
    (add_le_add (mul_le_mul_of_nonneg_left (hb i) hn) le_rfl)

omit [CommSemiring R] in
theorem grouped_width (hd₀ : 4 ≤ d) (hv : 24 ≤ v) {m : ℕ} (hm : A.Bound m) :
    (A.grouped C u hd v he F).Bound (groupFactor d * m) := by
  rintro ⟨i,z⟩ e
  apply ((C (A.which i)).width_growth u hd (A.width i) v z hd₀ he hv (hm i) e).trans
  apply Nat.mul_le_mul_right
  unfold groupFactor
  exact (Nat.mul_le_mul_right _ (show 2 ≤ 4 by decide)).trans (Nat.le_mul_of_pos_right _ (by omega))

omit [CommSemiring R] in
theorem grouped_count (hs : 2^n = 2*d) (hd₀ : 4 ≤ d) :
    (A.grouped C u hd v he F).count ≤ A.count * groupFactor d := by
  change Fintype.card (A.Layout × Omega n × Bool) ≤ _
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul_left
  rw [Fintype.card_prod,omega_card,Nat.pow_succ,Nat.mul_comm 2 n,pow_mul,hs,Fintype.card_bool]
  rw [groupFactor_eq]
  calc
    _ = 8*d^2*2 := by ring
    _ ≤ 8*d^2*d := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

set_option synthInstance.maxSize 512 in
include u hd he in
theorem group_exists (hp : A.Open) (h : p = q + samples n)
    (hs : 2^n = 2*d) (hd₀ : 4 ≤ d) (hv : 24 ≤ v) (hv' : v ≤ 131072)
    (protocol : PairProtocol R v) {m : ℕ} {b : ℝ} (hm : A.Bound m) (hb : A.EnergyBound b) :
    ∃ B : Family R V (StepBase V E d) g (nextDegree d),
      B.value = A.value ∧ B.count ≤ A.count * groupFactor d ∧
      B.Bound (groupFactor d * m) ∧
      B.EnergyBound (Price.rho * b + addition d * (A.positions:ℝ)^Price.beta) := by
  have hc : ∀ l, Nonempty ((A.graph l).Paint h) :=
    fun l ↦ (A.graph l).exists_paint h hs (hp l)
  let C := fun l ↦ Classical.choice (hc l)
  choose F hF using fun i ↦
    (C (A.which i)).step_eval u hd (A.width i) hd₀ he protocol (A.factors i)
  refine ⟨A.grouped C u hd v he F,?_,A.grouped_count C u hd v he F hs hd₀,
    A.grouped_width C u hd v he F hd₀ hv hm,A.grouped_energy C u hd v he F hd₀ hv hv' hb⟩
  unfold value
  change (∑ z : A.Term × Decisions g d V, _) = _
  rw [Fintype.sum_prod_type]
  exact Fintype.sum_congr _ _ fun i ↦ (hF i).symm

end SuperlinearMcsp.RegularNetwork.Family
