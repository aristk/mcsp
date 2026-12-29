/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.WideStore

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Signals as XOR words of masks

`XL`, `YL`, `HL`, `ZL` are XOR words: a constant part `K` plus the masks of the word positions.
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank
open scoped Classical

variable {w ℓ₁ ℓ₂ q m : ℕ}

namespace Slot

theorem off_lt_0 (s : Slot w ℓ₁ ℓ₂ q m) (h : s.part = 0) : s.off < ℓ₁ - hgt s.cl := by
  rcases s with ⟨β, ⟨π, o⟩ | ⟨π, o⟩⟩ | ⟨μ, ⟨π, o⟩⟩
  · exact o.2
  · simp [part] at h
  · simp [part] at h

theorem off_lt_1 (s : Slot w ℓ₁ ℓ₂ q m) (h : s.part = 1) : s.off < ℓ₂ - hgt s.cl := by
  rcases s with ⟨β, ⟨π, o⟩ | ⟨π, o⟩⟩ | ⟨μ, ⟨π, o⟩⟩
  · simp [part] at h
  · exact o.2
  · simp [part] at h

theorem off_lt_2 (s : Slot w ℓ₁ ℓ₂ q m) (h : s.part = 2) : s.off < ℓ₁ + w - hgt s.cl := by
  rcases s with ⟨β, ⟨π, o⟩ | ⟨π, o⟩⟩ | ⟨μ, ⟨π, o⟩⟩
  · simp [part] at h
  · simp [part] at h
  · exact o.2

end Slot

/-- Mask of the offset `o` of segments of class `C` in the part `p`. -/
noncomputable def maskP (p C o : ℕ) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  decide (s.part = p ∧ s.cl = C ∧ s.off = o)

/-- The constant part of the signal of class `C` on part `p`. -/
noncomputable def constP (p C : ℕ) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  decide (s.part = p ∧ s.cl ≠ C) && csel w s.pos C

/-- Mask of the suffix position `i` of class `C` in later blocks. -/
noncomputable def maskZ (ℓ₁ C i : ℕ) (s : Slot w ℓ₁ ℓ₂ q m) : Bool :=
  decide (s.part = 2 ∧ s.cl = C ∧ s.off = ℓ₁ - hgt C + i)

/-- Parts `0`, `1`, `2` with a constant part and the masks of the word positions. -/
theorem sig_eq_xorWs (p C len : ℕ) (u : Bits len) (f : Slot w ℓ₁ ℓ₂ q m → Bool)
    (hf : ∀ s : Slot w ℓ₁ ℓ₂ q m, f s =
      if s.part = p then (if s.cl = C then ext u s.off else csel w s.pos C) else false) :
    xorWs (constP p C) (fun o : Fin len => maskP p C o.val) u = f := by
  funext s
  rw [hf]
  by_cases hp : s.part = p
  · by_cases hc : s.cl = C
    · by_cases hl : s.off < len
      · rw [xorWs_one (constP p C) _ u ⟨s.off, hl⟩]
        · simp [constP, hp, hc, ext, hl]
        · simp [maskP, hp, hc]
        · intro o ho
          simp only [maskP, decide_eq_false_iff_not]
          rintro ⟨-, -, h⟩
          exact ho (Fin.ext h.symm)
      · rw [xorWs_none]
        · simp [constP, hp, hc, ext, hl]
        · intro o
          have : s.off ≠ o.val := by have := o.2; omega
          simp [maskP, this]
    · rw [xorWs_none]
      · simp [constP, hp, hc]
      · intro o; simp [maskP, hc]
  · rw [xorWs_none]
    · simp [constP, hp]
    · intro o; simp [maskP, hp]

theorem Hv_eq (C : ℕ) (u : ℕ → Bool) (hu : ∀ i, ℓ₁ - hgt C ≤ i → u i = false)
    (s : Slot w ℓ₁ ℓ₂ q m) :
    Hv ℓ₁ C u s = if s.part = 2 then (if s.cl = C then u s.off else csel w s.pos C) else false := by
  unfold Hv
  by_cases h2 : s.part = 2
  · by_cases hc : s.cl = C
    · simp only [h2, hc, ite_true]
      by_cases hl : s.off < ℓ₁ - hgt C
      · simp [hl]
      · have := hu s.off (by omega)
        simp [hl, this]
    · simp [h2, hc]
  · simp [h2]

theorem XL_eq (C : Fin (2 * w + 1)) (u : Bits (ℓ₁ - hgt C.val)) :
    xorWs (constP 0 C.val) (fun o : Fin (ℓ₁ - hgt C.val) => maskP 0 C.val o.val) u =
      (XL ⟨C, u⟩ : Slot w ℓ₁ ℓ₂ q m → Bool) :=
  sig_eq_xorWs 0 C.val _ u _ (fun s => rfl)

theorem YL_eq (C : Fin (2 * w + 1)) (u : Bits (ℓ₂ - hgt C.val)) :
    xorWs (constP 1 C.val) (fun o : Fin (ℓ₂ - hgt C.val) => maskP 1 C.val o.val) u =
      (YL ⟨C, u⟩ : Slot w ℓ₁ ℓ₂ q m → Bool) :=
  sig_eq_xorWs 1 C.val _ u _ (fun s => rfl)

theorem HL_eq (C : Fin (2 * w + 1)) (u : Bits (ℓ₁ - hgt C.val)) :
    xorWs (constP 2 C.val) (fun o : Fin (ℓ₁ - hgt C.val) => maskP 2 C.val o.val) u =
      (HL ℓ₁ ⟨C, u⟩ : Slot w ℓ₁ ℓ₂ q m → Bool) := by
  refine sig_eq_xorWs 2 C.val _ u _ (fun s => ?_)
  exact Hv_eq C.val (ext u) (fun i hi => by simp [ext, show ¬ i < ℓ₁ - hgt C.val by omega]) s

theorem ZL_eq (C : Fin (2 * w + 1)) (t : Bits w) :
    xorWs (fun _ => false) (fun i : Fin w => maskZ ℓ₁ C.val i.val) t =
      (ZL ℓ₁ (C, t) : Slot w ℓ₁ ℓ₂ q m → Bool) := by
  funext s
  unfold ZL Zv
  by_cases hz : s.part = 2 ∧ s.cl = C.val ∧ ℓ₁ - hgt C.val ≤ s.off
  · rw [ite_eq_left hz]
    by_cases hi : s.off - (ℓ₁ - hgt C.val) < w
    · rw [xorWs_one (fun _ => false) _ t ⟨s.off - (ℓ₁ - hgt C.val), hi⟩]
      · simp [ext, hi]
      · simp [maskZ, hz.1, hz.2.1]; omega
      · intro o ho
        simp only [maskZ, decide_eq_false_iff_not]
        rintro ⟨-, -, h⟩
        exact ho (Fin.ext (by simp only; omega))
    · rw [xorWs_none]
      · simp [ext, hi]
      · intro o
        have : s.off ≠ ℓ₁ - hgt C.val + o.val := by have := o.2; omega
        simp [maskZ, this]
  · rw [ite_eq_right hz]
    rw [xorWs_none]
    intro o
    simp only [maskZ, decide_eq_false_iff_not]
    rintro ⟨h1, h2, h3⟩
    exact hz ⟨h1, h2, by omega⟩

end DenseMcsp
