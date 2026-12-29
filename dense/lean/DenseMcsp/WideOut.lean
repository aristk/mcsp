/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideSig

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# The output of the wide lookup at the level of slots
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

section Out

variable {w ℓ₁ ℓ₂ q m a d : ℕ} (idx : Bits a → Slot w ℓ₁ ℓ₂ q m) (data : Bits a → Fin d → Bool)
  (asg : Lab w ℓ₁ × Bits w → Gt w q d) (hw : w ≤ ℓ₁)

/-- The gate feeding position `π` of the copy of `Φ` of block `b` and column `j`. -/
noncomputable def gateB (b : Fin (q + m)) (j : Fin d) (π : Pos w) : Gt w q d :=
  if h : b.val < q then (⟨b.val, h⟩, j, π)
  else lg idx data asg hw ⟨b.val - q, by have := b.2; omega⟩ j π

/-- The copy of `Φ` of block `b` and column `j`. -/
noncomputable def phiB (b : Fin (q + m)) (j : Fin d) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  phi w (fun π => Gv idx data asg (gateB idx data asg hw b j π) s)

/-- The block indicator. -/
def indB (b : Fin (q + m)) (s : Slot w ℓ₁ ℓ₂ q m) : Bool := decide (s.blk = b.val)

/-- The output column `j` at a slot. -/
noncomputable def outS (j : Fin d) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  decide (∃ b : Fin (q + m), (phiB idx data asg hw b j s && indB b s) = true)

theorem Slot.blk_lt (s : Slot w ℓ₁ ℓ₂ q m) : s.blk < q + m := by
  rcases s with ⟨β, _⟩ | ⟨μ, _⟩
  · have := β.2; simp only [Slot.blk]; omega
  · have := μ.2; simp only [Slot.blk]; omega

theorem phiB_blk (hinj : Function.Injective asg) (b : Fin (q + m)) (j : Fin d)
    (s : Slot w ℓ₁ ℓ₂ q m) (h : s.blk = b.val) : phiB idx data asg hw b j s = Dv idx data j s := by
  rcases s with ⟨β, ⟨π₀, o₀⟩ | ⟨π₀, o₀⟩⟩ | ⟨μ, ⟨π₀, o₀⟩⟩
  · have hb : b.val = β.val := h.symm
    have hq : b.val < q := by rw [hb]; exact β.2
    have e : (⟨b.val, hq⟩ : Fin q) = β := Fin.ext hb
    unfold phiB
    have : ∀ π, gateB idx data asg hw b j π = (β, j, π) := by
      intro π; simp only [gateB, dite_eq_left hq, e]
    simp only [this]
    exact phi_X idx data asg β j π₀ o₀
  · have hb : b.val = β.val := h.symm
    have hq : b.val < q := by rw [hb]; exact β.2
    have e : (⟨b.val, hq⟩ : Fin q) = β := Fin.ext hb
    unfold phiB
    have : ∀ π, gateB idx data asg hw b j π = (β, j, π) := by
      intro π; simp only [gateB, dite_eq_left hq, e]
    simp only [this]
    exact phi_Y idx data asg β j π₀ o₀
  · have hb : b.val = q + μ.val := h.symm
    have hq : ¬ b.val < q := by omega
    have e : (⟨b.val - q, by have := b.2; omega⟩ : Fin m) = μ := Fin.ext (by simp only; omega)
    unfold phiB
    have : ∀ π, gateB idx data asg hw b j π = lg idx data asg hw μ j π := by
      intro π; simp only [gateB, dite_eq_right hq, e]
    simp only [this]
    exact phi_L idx data asg hw hinj μ j π₀ o₀

theorem outS_eq (hinj : Function.Injective asg) (j : Fin d) (s : Slot w ℓ₁ ℓ₂ q m) :
    outS idx data asg hw j s = Dv idx data j s := by
  have hlt := s.blk_lt
  apply Bool.eq_iff_iff.mpr
  simp only [outS, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb⟩
    simp only [Bool.and_eq_true, indB, decide_eq_true_eq] at hb
    rw [← phiB_blk idx data asg hw hinj b j s hb.2]
    exact hb.1
  · intro hD
    refine ⟨⟨s.blk, hlt⟩, ?_⟩
    simp only [Bool.and_eq_true, indB, decide_eq_true_eq]
    refine ⟨by rw [phiB_blk idx data asg hw hinj ⟨s.blk, hlt⟩ j s rfl]; exact hD, ?_⟩
    simp

end Out

end DenseMcsp
