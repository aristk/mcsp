/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.VMGroup

/-!
# Execution and cost of the full VM product pass
-/

noncomputable section

namespace SuperlinearMcsp.WordBlock.VM.Rank

open Expr ProgramISA WordRead Packet Streams Evaluator RankedLeaves Slices Fragment
open Accounting (Wiring)
open Control (Format)
open scoped Classical

variable {a k i H n base bank d pc : ℕ} {f : Format} {ro s : Data a}
  {w : Wiring} {K : Weighted.Kernel 2}

def item (w : Wiring) (i : ℕ) := w.groups.getD i ⟨[],[]⟩

theorem item_eq (hi : i < w.groups.length) : item w i = w.groups[i] := by
  rw [item,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

theorem member (hi : i < w.groups.length) : item w i ∈ w.groups := by
  rw [item_eq hi]
  exact List.getElem_mem hi

theorem reindex {α : Type} (w : Wiring) (f : Accounting.Group → α) :
    (List.range w.groups.length).map (fun i ↦ f (item w i)) = w.groups.map f := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_map,List.getElem_range,item_eq (by simpa using hj)]

structure Stored (s : Data a) (f : Format) (k base : ℕ) (w : Wiring) : Prop where
  count : Countdown.Value s 8 w.groups.length
  zero : Countdown.Value s 9 0
  frames : ∀ i, i < w.groups.length →
    Frame s f k base (i+1) (item w i).short (w.inputs (item w i))

def one (f : Format) (a H bank base : ℕ) :=
  program f a H bank base ;;ᵥ Countdown.decrement a 8

def all (f : Format) (a H bank base : ℕ) := Countdown.loop 8 (one f a H bank base)

def duration (f : Format) (H : ℕ) (w : Wiring) (g : Accounting.Group) :=
  time f H g.short (w.inputs g) + 10

def total (f : Format) (H : ℕ) (w : Wiring) :=
  5 + 38*w.groups.length + queries w f H * (leafCost f.d 14 + 17)

theorem code_size (f : Format) (a H bank base : ℕ) :
    (all f a H bank base).size ≤ leafCost f.d 14 + 50 := by
  rw [all,Countdown.size]
  change 5 + ((program f a H bank base).size + 10) ≤ _
  have := size f a H bank base
  omega

theorem sum_duration (f : Format) (H : ℕ) (w : Wiring) :
    5*(w.groups.length+1) + (w.groups.map (duration f H w)).sum = total f H w := by
  suffices ∀ gs : List Accounting.Group,
      5*(gs.length+1) + (gs.map (duration f H w)).sum =
        5+38*gs.length + (gs.map (fun g ↦ (ranks f H g.short (w.inputs g)).length)).sum *
          (leafCost f.d 14 + 17) from this w.groups
  intro gs
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      Nat.add_mul,duration,time,ranks,List.length_range]
    omega

theorem one_group (hf : Fits f H k a) (hl : Loaded ro bank K f H k) (hm : Work a f.d)
    (hw : Forest.Ready w f H) (ht : Stored s f k base w) (hi : i < w.groups.length) :
    Effect (one f a H bank base) ro (Expr.set s 8 (i+1)) (duration f H w (item w i))
      (Expr.set s 8 i) (WeightedForest.leafProduct K w f (item w i)) := by
  have hlow := hm.low
  have hr := hm.headroom
  have ht' := (ht.frames i hi).keep ((Kept.refl s).write (by decide : 8 < 10) hlow (i+1))
  have hs : w.groups.length < 2 ^ a := by
    rw [← show _ = w.groups.length from ht.count]
    exact Fin.isLt _
  have hc := Countdown.self s 8 (lt_of_le_of_lt hi hs)
  have hz := Countdown.other ht.zero (i+1) (by omega) (by omega : 8 < localSize a) (by decide)
  have g := group_ok hf hl hm (hw.fields _ (member hi)) (hw.single _ (member hi))
    ht' hc (Nat.succ_pos _) hz
  have h := Countdown.tick ro (by omega) hc (by omega)
  rw [Countdown.overwrite] at h
  exact g.append h

theorem all_groups (hf : Fits f H k a) (hl : Loaded ro bank K f H k) (hm : Work a f.d)
    (hw : Forest.Ready w f H) (ht : Stored s f k base w) :
    Effect (all f a H bank base) ro s (total f H w) (Expr.set s 8 0)
      (w.groups.map (WeightedForest.leafProduct K w f)).prod := by
  have hr := hm.headroom
  have hlow := hm.low
  have hs : w.groups.length < 2 ^ a := by
    rw [← show _ = w.groups.length from ht.count]
    exact Fin.isLt _
  have h := Countdown.run (show 8 < localSize a by omega) (by omega)
    (n := w.groups.length) (Expr.set s 8) (fun i ↦ duration f H w (item w i))
    (fun i ↦ WeightedForest.leafProduct K w f (item w i))
    (fun _ hi ↦ Countdown.self s 8 (hi.trans_lt hs)) (fun _ hi ↦ one_group hf hl hm hw ht hi)
  rw [reindex w (duration f H w),reindex w (WeightedForest.leafProduct K w f),
      Countdown.restore ht.count,sum_duration] at h
  exact h

theorem run (hf : Fits f H k a) (hl : Loaded ro bank K f H k) (hm : Work a f.d)
    (hw : Forest.Ready w f H) (ht : Stored s f k base w)
    (hi : Code.Installed ro pc ((all f a H bank base).emit pc 0)) :
    Sem ro s (wordOfNat a pc) (total f H w) (w.groups.map (WeightedForest.leafProduct K w f)).prod :=
  (all_groups hf hl hm hw ht).finish hi

end SuperlinearMcsp.WordBlock.VM.Rank
