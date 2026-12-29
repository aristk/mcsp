/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeReaders
import DenseMcsp.CaseSource

set_option linter.unusedSectionVars false

/-!
# Independence of two sources (nineteenth part)

In a minimal plan, a source is not constant on the cell, and a second source varies on both
halves of the cell cut by the first: otherwise it would be a constant or a literal of the first.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Two points of the cell with the same value of `a` have the same value of `b`, if `b` is
constant on one half of the cell. -/
theorem key_factor {E : System ι} {a b : Form ι} {Z : ι → Bool} (hZ : InCell E Z) {X1 X2 : ι → Bool}
    (hX1 : InCell E X1) (hX2 : InCell E X2) (haX : a.bit X1 = a.bit X2)
    (hb : ∀ W, InCell E W → a.bit W = a.bit Z → b.bit W = b.bit Z) : b.bit X1 = b.bit X2 := by
  classical
  set δ := shift X1 X2 with hδ
  have hZ' : InCell E (shift δ Z) := inCell_shift hX1 hX2 hZ
  have hal : a.lin δ = 0 := by
    have hv : a.value X1 = a.value X2 :=
      zmod2_eq_of_decide (show decide (a.value X1 = 1) = decide (a.value X2 = 1) from haX)
    have hy := Form.value_shift a δ X1
    rw [hδ, shift_shift_left] at hy
    linear_combination -hy - hv
  have haZ' : a.bit (shift δ Z) = a.bit Z := by
    unfold Form.bit
    rw [Form.value_shift, hal, add_zero]
  have hbZ' := hb _ hZ' haZ'
  have hbl : b.lin δ = 0 := by
    have hv : b.value (shift δ Z) = b.value Z :=
      zmod2_eq_of_decide (show decide (b.value (shift δ Z) = 1) = decide (b.value Z = 1) from hbZ')
    have hy := Form.value_shift b δ Z
    linear_combination -hy + hv
  have hy := Form.value_shift b δ X1
  rw [hδ, shift_shift_left] at hy
  have hv : b.value X2 = b.value X1 := by rw [hy, ← hδ, hbl, add_zero]
  unfold Form.bit
  rw [hv]

/-- If `b` is constant on one half of the cell cut by `a`, it is a constant or a literal of `a`
on the cell. -/
theorem factor_of_not_varies {E : System ι} {a b : Form ι} (hva : Varies E a) (β : Bool)
    (hnv : ¬ Varies ((a, β) :: E) b) :
    (∃ c, ∀ X, InCell E X → b.bit X = c) ∨ (∃ s, ∀ X, InCell E X → b.bit X = xor (a.bit X) s) := by
  obtain ⟨X0, Y0, hX0, hY0, ha0, ha1⟩ := hva
  obtain ⟨Z, hZ, haZ⟩ : ∃ Z, InCell E Z ∧ a.bit Z = β := by
    cases β
    · exact ⟨X0, hX0, ha0⟩
    · exact ⟨Y0, hY0, ha1⟩
  have hb : ∀ W, InCell E W → a.bit W = a.bit Z → b.bit W = b.bit Z := by
    intro W hW haW
    refine const_of_not_varies hnv ?_ ?_
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact haW.trans haZ
      · exact hW p hp
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact haZ
      · exact hZ p hp
  have key : ∀ X1 X2, InCell E X1 → InCell E X2 → a.bit X1 = a.bit X2 → b.bit X1 = b.bit X2 :=
    fun X1 X2 h1 h2 h => key_factor hZ h1 h2 h hb
  have hfac : ∀ X, InCell E X → b.bit X = if a.bit X then b.bit Y0 else b.bit X0 := by
    intro X hX
    cases haX : a.bit X
    · simpa using key X X0 hX hX0 (by rw [haX, ha0])
    · simpa using key X Y0 hX hY0 (by rw [haX, ha1])
  cases h0 : b.bit X0 <;> cases h1 : b.bit Y0
  · left; exact ⟨false, fun X hX => by rw [hfac X hX, h0, h1]; simp⟩
  · right; exact ⟨false, fun X hX => by rw [hfac X hX, h0, h1]; cases a.bit X <;> rfl⟩
  · right; exact ⟨true, fun X hX => by rw [hfac X hX, h0, h1]; cases a.bit X <;> rfl⟩
  · left; exact ⟨true, fun X hX => by rw [hfac X hX, h0, h1]; simp⟩

section vary

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

/-- In a minimal plan a source is not constant on the cell. -/
theorem Minimal.source_varies (hM : Minimal E φ P) (hne : ∃ X, InCell E X) {x : ℕ}
    {a : Form ι} (hx : P.node x = .source a) (hxl : x < P.len) : Varies E a := by
  by_contra hnv
  obtain ⟨X0, hX0⟩ := hne
  exact hM.not_const hxl (by rw [hx]; simp [Instr.cost]) (a.bit X0) fun X hX w hw => by
    have := hw x hxl
    rw [hx] at this
    rw [this]
    exact const_of_not_varies hnv hX hX0

/-- In a minimal plan, a source `b` read after `a` varies on both halves of the cell cut by
`a`. -/
theorem Minimal.second_varies (hM : Minimal E φ P) (hne : ∃ X, InCell E X) {x y : ℕ}
    {a b : Form ι} (hx : P.node x = .source a) (hy : P.node y = .source b) (hxy : x < y)
    (hyl : y < P.len) (β : Bool) : Varies ((a, β) :: E) b := by
  have hxl : x < P.len := lt_trans hxy hyl
  have hva := hM.source_varies hne hx hxl
  by_contra hnv
  have hcy : 0 < (P.node y).cost := by rw [hy]; simp [Instr.cost]
  rcases factor_of_not_varies hva β hnv with ⟨c, hc⟩ | ⟨s, hs⟩
  · exact hM.not_const hyl hcy c fun X hX w hw => by
      have := hw y hyl
      rw [hy] at this
      rw [this]
      exact hc X hX
  · exact hM.not_twin hxy hyl hcy s fun X hX w hw => by
      have h1 := hw y hyl
      have h2 := hw x hxl
      rw [hy] at h1
      rw [hx] at h2
      rw [h1, h2]
      exact hs X hX

end vary

end DenseMcsp
