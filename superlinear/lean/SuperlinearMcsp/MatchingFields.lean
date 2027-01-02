/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MatchingProbe
import SuperlinearMcsp.MatchingColumns
import SuperlinearMcsp.PrepareBlocks

/-!
# Preparing the compacted table and the request array at the same four ports
-/

noncomputable section

namespace SuperlinearMcsp.MatchingBatch

open ParityCost
open DirectMatching (entryTag requestTag)
open BatchRows (K W X rowCount slotsPerBank banks)
open Records (Prescribed)
open Research.LookupBank Research.B2 Research.WireBuild Wires
open scoped Classical

variable {h w n : ℕ} {A : Set (Table n)} {x : Bits n → Request h w}

set_option exponentiation.threshold 300

def job (s : Data h w) (u : Request h w) := s.job u.1 u.2

theorem row_data (s : Data h w) (hi : s.idx = banks (2^h)) (hc : Constants A)
    (hx : (incoming h w).live A x) :
    Available A (h+1) (fun b ↦ entryTag (job s (x b)).a (job s (x b)).B) ∧
    Available A (h+1) (fun b ↦ requestTag (job s (x b)).d (job s (x b)).C) := by
  have lu := supplied s hc hx
  have H (k) :
      (integer (rowCount h) (h+1)).live A (fun b ↦ (job s (x b)).a k) ∧
      (integer (rowCount h) (h+1)).live A (fun b ↦ (job s (x b)).d k) ∧
      Ready A (fun b ↦ ((job s (x b)).B k).1) ∧
      Ready A (fun b ↦ ((job s (x b)).B k).2.1) ∧
      Ready A (fun b ↦ ((job s (x b)).B k).2.2) ∧
      Ready A (fun b ↦ ((job s (x b)).C k).1) ∧
      Ready A (fun b ↦ ((job s (x b)).C k).2.1) ∧
      Ready A (fun b ↦ ((job s (x b)).C k).2.2) := by
    obtain ⟨⟨b,i⟩,rfl⟩ := s.idx.surjective k
    simp only [job,Layer.job,DirectEvaluation.req,DirectEvaluation.rows,
      DirectEvaluation.wanted,Equiv.symm_apply_apply,hi]
    have ha := RowPins.prefixed (x := fun u ↦ (x u).1.a i) hc (hx.1.a i)
    have hp := RowPins.prefixed (x := fun u ↦ (x u).1.p i) hc (hx.1.p i)
    let ix := fun j ↦ s.e.symm (i,j)
    cases b
    · exact ⟨hp false,ha false,hc.fixed 0,lu.three.r.rewire ix,lu.four.r.rewire ix,
        hc.fixed 0,lu.three.l.rewire ix,lu.four.l.rewire ix⟩
    · have hleft : Ready A (fun u ↦ (s.input (x u).1).data.1) :=
        fun j ↦ hx.1.x (s.e j).1 (s.e j).2
      have hright : Ready A (fun u ↦ (s.input (x u).1).data.2) :=
        fun j ↦ hx.1.y (s.e j).1 (s.e j).2
      exact ⟨ha true,hp true,hleft.rewire ix,lu.one.l.rewire ix,lu.two.l.rewire ix,
        hright.rewire ix,lu.one.r.rewire ix,lu.two.r.rewire ix⟩
  exact ⟨⟨fun i j ↦ hc (i.val.testBit j.val),fun i ↦ (H i).1,fun i ↦ (H i).2.2.1,
      fun i ↦ (H i).2.2.2.1,fun i ↦ (H i).2.2.2.2.1⟩,
    ⟨fun i ↦ (H i).2.1,fun i j ↦ hc (i.val.testBit j.val),fun i ↦ (H i).2.2.2.2.2.1,
      fun i ↦ (H i).2.2.2.2.2.2.1,fun i ↦ (H i).2.2.2.2.2.2.2⟩⟩

def rowBits (s : Data h w) (u : Request h w)
    (i : (Bool × Fin 4) × (Short h × W w)) :=
  let v := s.fields u.1 u.2 i.1.2
  if i.1.1 then v.x i.2.1 i.2.2 else v.y i.2.1 i.2.2

def fieldCost (h w : ℕ) :=
  8 * (340 * (rowCount h*w) + scanCost (slotsPerBank h) (h+1) w)

variable (D : Config h w) (y : Prescribed (X h w))

theorem prepare :
    Prepares (incoming h w) (small h w)
      (fun u ↦ (D.layer y).fields u.1 u.2) (fieldCost h w) := by
  apply Prepares.from_cost (y := rowBits (D.layer y))
  · intro n A x hc hx
    have H := row_data (D.layer y) rfl hc hx
    have ht : h+1+(h+1) < w := by have := D.hh; have := D.hw; omega
    have hw : 2*(rowCount h*rowCount h) ≤ 2^w := by
      rw [RoutedFields.tag_width]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [fieldCost,show 8 = Fintype.card (Bool × Fin 4) by simp]
    apply Wires.Cost.parallel
    rintro ⟨b,i⟩
    cases b
    · exact four_cost (RowPins.length h) (Config.short D.hh) hw ht hc D.move
        (s := fun b ↦ (x b).2.2.2.1) hx.2.2.2.1 H.2 i
    · exact four_cost (RowPins.length h) (Config.short D.hh) hw ht hc D.move
        (s := fun b ↦ (x b).2.2.2.2.1) hx.2.2.2.2.1 H.1 i
  · intro n A x _ hx hu i
    exact ⟨hx.2.2.2.2.2.1,hx.2.2.2.2.2.2,fun j ↦
      ⟨fun k ↦ hu ((true,i),j,k),fun k ↦ hu ((false,i),j,k)⟩⟩

end SuperlinearMcsp.MatchingBatch
