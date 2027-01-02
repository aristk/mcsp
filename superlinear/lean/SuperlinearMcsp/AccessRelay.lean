/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/

import SuperlinearMcsp.AccessSlices
import SuperlinearMcsp.ScheduledSort
import SuperlinearMcsp.StageChecks
import SuperlinearMcsp.BatchNode

/-!
# Replacing all three memory-sort transfers by word routing tests

The checks left outside the tests are scans and the accepting-state
bit. In particular we do not require a circuit that sorts all records
with a logarithmic number of stages.
-/

noncomputable section

namespace SuperlinearMcsp.AccessSlices

open Router Padding AccessKeys ThreeStage Initialization Memory
open scoped Classical

variable {b c H n ℓ s t : ℕ} {R T I : Type} [CommRing R] [Fintype T] [Fintype I]

def move (c : ℕ) (F : Instance H → T → R) (hn : n = 2^H)
    (x y : I → Row n (Key b)) (m : I → Maps n) : R :=
  ∏ k, ∏ i : Lane c, ∑ z, F (request hn (x k) (y k) (m k) i) z

variable {F : Instance H → T → R}

theorem move_eq (hf : ShiftLeg.Exact F) (hp : 0 < H) (hw : b ≤ c*H) (hn : n = 2^H)
    (x y : I → Row n (Key b)) (m : I → Maps n) :
    move c F hn x y m = if stageReady x y m then 1 else 0 := by
  have he (k : I) (i : Lane c) : (∑ z, F (request hn (x k) (y k) (m k) i) z) =
      if Routes (request hn (x k) (y k) (m k) i) then 1 else 0 :=
    (hf _).trans (if_congr (check_pack _) rfl rfl)
  unfold move stageReady
  simp only [he,Subcalls.prod_filter,Finset.prod_const_one,routes hp hw]
  congr 1

def contribution (c : ℕ) (F : Instance H → T → R) (hn : s+s = 2^H)
    (e : Slots ℓ s t) (u v : Input ℓ s (Key b))
    (w : Witness ℓ s t (Key b)) (r : Bool) : R :=
  move c F hn (block (u ∘ finProdFinEquiv)) (block w.localRows) w.firstMaps *
  move c F hn (block (w.localRows ∘ (middle ℓ s).symm)) (flat e w.log.rows) w.log.mid *
  move c F hn (flat e (jump w.log.rows)) (block (v ∘ finProdFinEquiv)) w.log.last *
  (if stageScans e v w ∧ adjacent zeros zeros (rows v) then ↑r.toNat else 0)

private theorem filter_mul (p q : Prop) [Decidable p] [Decidable q] (a : R) :
    (if p then 1 else 0) * (if q then a else 0) = if p ∧ q then a else 0 := by
  by_cases h : p <;> simp [h]

theorem contribution_eq (hf : ShiftLeg.Exact F) (hp : 0 < H) (hw : b ≤ c*H)
    (hn : s+s = 2^H) (e : Slots ℓ s t) (u v : Input ℓ s (Key b))
    (w : Witness ℓ s t (Key b)) (r : Bool) :
    contribution c F hn e u v w r =
      ↑(if ScheduledRam.verified e u v w then r.toNat else 0) := by
  unfold contribution
  rw [move_eq hf hp hw,move_eq hf hp hw,move_eq hf hp hw,
    filter_mul,filter_mul,filter_mul,Nat.cast_ite,Nat.cast_zero]
  exact if_congr (by simp only [ScheduledRam.verified,checks_iff,and_assoc]) rfl rfl

def count (c : ℕ) (F : Instance H → T → R) (hn : s+s = 2^H)
    (e : Slots ℓ s t) (u : Input ℓ s (Key b)) (r : Bool) : R :=
  ∑ v : Input ℓ s (Key b), ∑ w : Witness ℓ s t (Key b),
    contribution c F hn e u v w r

theorem count_eq (hf : ShiftLeg.Exact F) (hp : 0 < H) (hw : b ≤ c*H)
    (hn : s+s = 2^H) (e : Slots ℓ s t) (u : Input ℓ s (Key b)) (r : Bool) :
    count c F hn e u r = (ScheduledRam.value e u r : R) := by
  simp only [count,contribution_eq hf hp hw,ScheduledRam.value,Nat.cast_sum]

end SuperlinearMcsp.AccessSlices
