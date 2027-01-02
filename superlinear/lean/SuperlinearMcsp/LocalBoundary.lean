/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.BoundaryMasks
import SuperlinearMcsp.StageSort

/-!
# Checking a flattened order by blocks and boundary wires

A flat adjacent pair either lies inside one block or crosses from the last
slot of a block to the first slot of its successor.  The successor block is
reached by one of the fixed low-bit boundary XOR wires.
-/

namespace SuperlinearMcsp.ThreeStage

open Router ShiftLeg BoundaryMasks

variable {α : Type*} [LinearOrder α] {ℓ s : ℕ}

/-- The slot in the flattened array corresponding to a word and a local index. -/
def blockSlot (i : Router.Word ℓ) (a : Fin s) : Fin (2 ^ ℓ * s) :=
  finProdFinEquiv (i, a)

@[simp] theorem blockSlot_val (i : Router.Word ℓ) (a : Fin s) :
    (blockSlot i a).val = a.val + s * i.val := rfl

/-- The last local slot in a nonempty block. -/
def lastSlot (hs : 0 < s) : Fin s := ⟨s - 1, by omega⟩

/-- The first local slot in a nonempty block. -/
def firstSlot (hs : 0 < s) : Fin s := ⟨0, by omega⟩

/-- All adjacent comparisons that stay inside one block. -/
def blockComparisons (v : Fin (2 ^ ℓ * s) → α) : Prop :=
  ∀ i : Router.Word ℓ, ∀ a b : Fin s, a.val + 1 = b.val →
    v (blockSlot i a) < v (blockSlot i b)

/-- Adjacent block comparisons selected by the fixed boundary XOR wires. -/
def boundaryComparisons (hs : 0 < s) (v : Fin (2 ^ ℓ * s) → α) : Prop :=
  ∀ i : Router.Word ℓ, ∀ d : Fin ℓ,
    i.val + 1 = (ShiftLeg.xor i (BoundaryMasks.boundary d)).val →
      v (blockSlot i (lastSlot hs)) <
      v (blockSlot (ShiftLeg.xor i (BoundaryMasks.boundary d)) (firstSlot hs))

theorem flat_adjacent_split (hs : 0 < s)
    {x y : Fin (2 ^ ℓ * s)} (hxy : x.val + 1 = y.val) :
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    (px.1.val = py.1.val ∧ px.2.val + 1 = py.2.val) ∨
      (px.1.val + 1 = py.1.val ∧ px.2.val + 1 = s ∧ py.2.val = 0) := by
  dsimp
  let px := finProdFinEquiv.symm x
  let py := finProdFinEquiv.symm y
  have hx : blockSlot px.1 px.2 = x := finProdFinEquiv.apply_symm_apply x
  have hy : blockSlot py.1 py.2 = y := finProdFinEquiv.apply_symm_apply y
  have hxval : x.val = px.2.val + s * px.1.val := by
    calc
      x.val = (blockSlot px.1 px.2).val := congrArg Fin.val hx.symm
      _ = px.2.val + s * px.1.val := rfl
  have hyval : y.val = py.2.val + s * py.1.val := by
    calc
      y.val = (blockSlot py.1 py.2).val := congrArg Fin.val hy.symm
      _ = py.2.val + s * py.1.val := rfl
  have hquotx : x.val / s = px.1.val ∧ x.val % s = px.2.val :=
    (Nat.div_mod_unique hs).2 ⟨hxval.symm, px.2.isLt⟩
  have hquoty : y.val / s = py.1.val ∧ y.val % s = py.2.val :=
    (Nat.div_mod_unique hs).2 ⟨hyval.symm, py.2.isLt⟩
  have hle : px.1.val ≤ py.1.val := by
    calc
      px.1.val = x.val / s := hquotx.1.symm
      _ ≤ y.val / s := Nat.div_le_div_right (by omega)
      _ = py.1.val := hquoty.1
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · left
    refine ⟨heq, ?_⟩
    have hsum : px.2.val + s * px.1.val + 1 =
        py.2.val + s * py.1.val := by
      calc
        px.2.val + s * px.1.val + 1 = x.val + 1 := by rw [← hxval]
        _ = y.val := hxy
        _ = py.2.val + s * py.1.val := hyval
    rw [heq] at hsum
    have hsum' : (px.2.val + 1) + s * py.1.val =
        py.2.val + s * py.1.val := by
      calc
        (px.2.val + 1) + s * py.1.val =
            px.2.val + (1 + s * py.1.val) := Nat.add_assoc _ _ _
        _ = px.2.val + (s * py.1.val + 1) := by rw [Nat.add_comm 1]
        _ = (px.2.val + s * py.1.val) + 1 := (Nat.add_assoc _ _ _).symm
        _ = py.2.val + s * py.1.val := hsum
    exact Nat.add_right_cancel hsum'
  · right
    have hylimit : y.val ≤ s * (px.1.val + 1) := by
      rw [← hxy, hxval, Nat.mul_add]
      simp only [Nat.mul_one]
      omega
    have hstep : s * (px.1.val + 1) < s * (px.1.val + 2) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hs
    have hdivlt : y.val / s < px.1.val + 2 := by
      apply (Nat.div_lt_iff_lt_mul hs).2
      simpa [Nat.mul_comm] using hylimit.trans_lt hstep
    have hnext : px.1.val + 1 = py.1.val := by
      rw [hquoty.1] at hdivlt
      omega
    have hslots : px.2.val + 1 = s ∧ py.2.val = 0 := by
      have hsum : px.2.val + s * px.1.val + 1 =
          py.2.val + s * py.1.val := by omega
      rw [← hnext, Nat.mul_add] at hsum
      simp only [Nat.mul_one] at hsum
      omega
    exact ⟨hnext, hslots.1, hslots.2⟩

/-- Flat strict increase is exactly blockwise and boundary-wire increase. -/
theorem increasing_iff_block_boundary (hs : 0 < s)
    (v : Fin (2 ^ ℓ * s) → α) :
    increasing v ↔ blockComparisons v ∧ boundaryComparisons hs v := by
  constructor
  · intro h
    constructor
    · intro i a b hab
      have hflat : (blockSlot i a).val + 1 = (blockSlot i b).val := by
        simp only [blockSlot_val]
        omega
      exact h (blockSlot i a) (blockSlot i b) hflat
    · intro i d hwire
      have hlast : (lastSlot hs).val + 1 = s := by
        simp [lastSlot]
        omega
      have hflat :
          (blockSlot i (lastSlot hs)).val + 1 =
            (blockSlot (ShiftLeg.xor i (BoundaryMasks.boundary d)) (firstSlot hs)).val := by
        simp only [blockSlot_val, firstSlot]
        rw [← hwire, Nat.mul_add]
        simp only [Nat.mul_one]
        omega
      exact h (blockSlot i (lastSlot hs))
        (blockSlot (ShiftLeg.xor i (BoundaryMasks.boundary d)) (firstSlot hs)) hflat
  · rintro ⟨hblock, hboundary⟩ x y hxy
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    have hx : blockSlot px.1 px.2 = x := finProdFinEquiv.apply_symm_apply x
    have hy : blockSlot py.1 py.2 = y := finProdFinEquiv.apply_symm_apply y
    rcases flat_adjacent_split hs hxy with hlocal | ⟨hwords, hlast, hfirst⟩
    · have hwords' : px.1 = py.1 := Fin.ext hlocal.1
      have h := hblock px.1 px.2 py.2 hlocal.2
      rw [← hx, ← hy, ← hwords']
      exact h
    · have hwords' : px.1.val + 1 = py.1.val := hwords
      obtain ⟨d, hmask⟩ :=
        BoundaryMasks.exists_boundary_xor px.1 py.1 hwords'
      have hwire : px.1.val + 1 =
          (ShiftLeg.xor px.1 (BoundaryMasks.boundary d)).val := by
        rw [hmask]
        exact hwords'
      have hlastEq : px.2 = lastSlot hs := by
        have hlastVal : px.2.val + 1 = s := by simpa [px, py] using hlast
        apply Fin.ext
        change px.2.val = s - 1
        omega
      have hfirstEq : py.2 = firstSlot hs := by
        have hfirstVal : py.2.val = 0 := by simpa [px, py] using hfirst
        apply Fin.ext
        change py.2.val = 0
        exact hfirstVal
      have hleft : blockSlot px.1 (lastSlot hs) = x := by
        rw [← hlastEq]
        exact hx
      have hright :
          blockSlot (ShiftLeg.xor px.1 (BoundaryMasks.boundary d)) (firstSlot hs) = y := by
        rw [hmask, ← hfirstEq]
        exact hy
      have h := hboundary px.1 d hwire
      rw [← hleft, ← hright]
      exact h

omit [LinearOrder α] in
/-- A flat adjacent edge is either an edge inside a block, or an incoming
edge from the last slot of the predecessor block. This version is stated for
an arbitrary relation, so it can be reused for order and replay checks. -/
theorem adjacent_iff_block_boundary_incoming (hs : 0 < s)
    (R : α → α → Prop) (v : Fin (2 ^ ℓ * s) → α) :
    (∀ x y : Fin (2 ^ ℓ * s), x.val + 1 = y.val → R (v x) (v y)) ↔
      (∀ i : Router.Word ℓ, ∀ a b : Fin s, a.val + 1 = b.val →
        R (v (blockSlot i a)) (v (blockSlot i b))) ∧
      (∀ i : Router.Word ℓ, ∀ d : Fin ℓ,
        (ShiftLeg.xor i (BoundaryMasks.boundary d)).val + 1 = i.val →
          R (v (blockSlot (ShiftLeg.xor i (BoundaryMasks.boundary d)) (lastSlot hs)))
            (v (blockSlot i (firstSlot hs)))) := by
  constructor
  · intro h
    constructor
    · intro i a b hab
      apply h
      simp only [blockSlot_val]
      omega
    · intro i d hwire
      apply h
      have hlast : (lastSlot hs).val + 1 = s := by
        simp [lastSlot]
        omega
      simp only [blockSlot_val, firstSlot]
      rw [← hwire, Nat.mul_add]
      simp only [Nat.mul_one]
      omega
  · rintro ⟨hblock, hboundary⟩ x y hxy
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    have hx : blockSlot px.1 px.2 = x := finProdFinEquiv.apply_symm_apply x
    have hy : blockSlot py.1 py.2 = y := finProdFinEquiv.apply_symm_apply y
    rcases flat_adjacent_split hs hxy with hlocal | ⟨hwords, hlast, hfirst⟩
    · have hwords' : px.1 = py.1 := Fin.ext hlocal.1
      have h := hblock px.1 px.2 py.2 hlocal.2
      rw [← hx, ← hy, ← hwords']
      exact h
    · obtain ⟨d, hforward, hbackward⟩ :=
        BoundaryMasks.boundary_xor_pair (i := px.1) (j := py.1) hwords
      have hwire :
          (ShiftLeg.xor py.1 (BoundaryMasks.boundary d)).val + 1 = py.1.val := by
        rw [hbackward]
        exact hwords
      have hlastEq : px.2 = lastSlot hs := by
        have hlastVal : px.2.val + 1 = s := by simpa [px, py] using hlast
        apply Fin.ext
        change px.2.val = s - 1
        omega
      have hfirstEq : py.2 = firstSlot hs := by
        have hfirstVal : py.2.val = 0 := by simpa [px, py] using hfirst
        apply Fin.ext
        change py.2.val = 0
        exact hfirstVal
      have hleft :
          blockSlot (ShiftLeg.xor py.1 (BoundaryMasks.boundary d)) (lastSlot hs) = x := by
        rw [hbackward, ← hlastEq]
        exact hx
      have hright : blockSlot py.1 (firstSlot hs) = y := by
        rw [← hfirstEq]
        exact hy
      have h := hboundary py.1 d hwire
      rw [← hleft, ← hright]
      exact h

end SuperlinearMcsp.ThreeStage
