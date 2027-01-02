/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.FinalLayer
import SuperlinearMcsp.PacketFamily
import SuperlinearMcsp.PacketMass

/-!
# Resource bounds for the packet decoder

The per-position external field bound and total external bit count are
kept separate. The latter charges each original input bit only once.
-/

noncomputable section

namespace SuperlinearMcsp.FinalLayer

open RegularNetwork hiding copies
open RegularNetwork.Family InitialBundles PreparedInput LaterScale Trigger
open scoped Classical

variable {H₀ H J₀ c v : ℕ}

open GraphPackets LayoutFit

def upper (H : ℕ) := copies H - j H

def ports (H₀ : ℕ) := baseDegree H₀ + 1

theorem row_bits (H₀ H : ℕ) :
    copies H = upper H + (format H (ports H₀)).j := by
  change copies H = upper H + j H
  unfold upper copies j
  omega

variable {G : Repeated H₀ H} (B : Output G c)

theorem rows :
    Fintype.card (Row (upper H) B.V) ≤ LaterScale.groups H₀ H := by
  apply (Nat.le_div_iff_mul_le (show 0 < J H from Nat.two_pow_pos _)).mpr
  have he : Fintype.card (Row (upper H) B.V) * J H = B.sums.positions := by
    unfold RegularNetwork.Family.positions
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    have h : copies H = upper H + j H := row_bits H₀ H
    rw [h,pow_add,J,Nat.mul_right_comm]
  rw [he,← B.slots]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

variable {L : Type} (r : Rules B.sums L (U H))

structure External : Prop where
  localSize : ∀ i x y, (r.external i x y).length ≤ U H * W H
  allBits : ∀ i x, (∑ y, (r.external i x y).length) ≤
    Q H₀ H * (ScheduledRam.given H + index H₀ H)

theorem fit (hr : External B r) (x : WordRead.Bits) (i : B.sums.Term) :
    Size H₀ H (ports H₀) (c + ports H₀)
      (termWiring B.sums (row_bits H₀ H) r x i) := by
  let h := row_bits H₀ H
  let F := format H (ports H₀)
  let a := B.sums.shape i
  let e := r.external i x
  let l := cache h r.code (r.label i)
  let z := emptyFields (B.sums.width i)
  change Size _ _ _ _ (wiring a h l e (readFields z))
  refine ⟨valid _ _ _ _ _,?_,?_,?_,?_,?_,?_⟩
  · rw [wiring,cells_length]
    exact rows B
  · intro y hy
    obtain ⟨t,rfl⟩ := mem_cells.mp hy
    exact ends a h l t
  · intro y hy
    obtain ⟨t,rfl⟩ := mem_cells.mp hy
    exact cache_length h r.code (r.label i) t
  · intro y hy
    obtain ⟨t,rfl⟩ := mem_cells.mp hy
    intro k hk
    have hu := width_bound a h l e z (B.single i) (hr.localSize i x) t (⟨k,hk⟩ : Router.Word F.j)
    refine hu.trans ?_
    rw [Nat.add_comm (U H*W H),← Nat.succ_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) (Nat.le_succ _)
  · rw [shared_length]
    simp only [readFields,List.length_ofFn]
    exact (B.total i).trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      (Nat.le_succ _))
  · rw [external_length]
    exact hr.allBits i x

end SuperlinearMcsp.FinalLayer
