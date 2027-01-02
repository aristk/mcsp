/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.MaskFamily
import SuperlinearMcsp.Nearest
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Extending a dense family of tested masks to the cube

The real density hypothesis follows from the integer threshold of the
neighbor argument. The same choice of representative is used for every
evaluation of the map on the cube.
-/

noncomputable section

namespace SuperlinearMcsp.Splice

open Neighbors Finset
open scoped Classical

variable {n : ℕ}

def delta : ℝ := 1 / 2 ^ 85

theorem delta_pos : 0 < delta := by unfold delta; positivity

theorem fine_bound (n : ℕ) :
    (2 : ℝ) ^ ((1 - delta ^ 2) * (n : ℝ)) ≤ ↑(2 ^ (n - fine n) : ℕ) := by
  have hc : (fine n : ℝ) * 2 ^ 170 ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (2 ^ 170)
  have he : (fine n : ℝ) ≤ delta ^ 2 * n := by
    norm_num [delta] at hc ⊢
    linarith
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (n - fine n)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hfn : fine n ≤ n := Nat.div_le_self n _
  rw [Nat.cast_sub hfn]
  linarith

theorem loss_bound (n : ℕ) : (loss n : ℝ) ≤ delta * n := by
  have hc : (loss n : ℝ) * 2 ^ 85 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (2 ^ 85)
  norm_num [delta] at hc ⊢
  linarith

theorem close_real {a b : ℕ} (h : Close a b (256 * loss n)) :
    |(a : ℝ) - b| ≤ 256 * delta * n := by
  have h₁ : (b : ℝ) ≤ a + 256 * (loss n : ℝ) := by exact_mod_cast h.1
  have h₂ : (a : ℝ) ≤ b + 256 * (loss n : ℝ) := by exact_mod_cast h.2
  exact abs_le.mpr ⟨by linarith [loss_bound n], by linarith [loss_bound n]⟩

abbrev Bits (n : ℕ) := Cube (Fin n)

variable {S : Finset (Pair (Fin n))} {s : S → Finset (S × S)}
  {M : Pair (Fin n) → Bits n → Bits n → Prop}

set_option maxRecDepth 4096

theorem extend {F : Finset S}
    (hsize : 2 ^ (n - fine n) ≤ F.card)
    (hinj : Set.InjOn (fun a : S ↦ a.val.1) ↑F) :
    ∃ x g : Bits n → Bits n, (∀ z, ∃ a ∈ F, a.val = (x z, g z)) ∧
      (∑ s, (Nearest.hamming s (x s) : ℝ)) ≤
        (Fintype.card (Bits n) : ℝ) * delta * n := by
  let A := F.image fun a ↦ a.val.1
  have ha : 2 ^ (n - fine n) ≤ A.card := by
    rwa [show A.card = F.card from card_image_of_injOn hinj]
  have hc : (2 : ℝ) ^ ((1 - delta ^ 2) * (n : ℝ)) ≤ A.card :=
    (fine_bound n).trans (by exact_mod_cast ha)
  obtain ⟨x, hx, hr⟩ := Nearest.nearest_expected_distance n delta delta_pos A hc
  have gy (z : Bits n) : ∃ y, ∃ a ∈ F, a.val = (x z, y) := by
    obtain ⟨a, ha, he⟩ := mem_image.mp (hx z)
    exact ⟨a.val.2, a, ha, Prod.ext he rfl⟩
  choose g hg using gy
  exact ⟨x, g, hg, hr⟩

set_option exponentiation.threshold 300

theorem Triples.extend (h : Triples S s M) (ht : 2 ^ 264 ≤ n)
    (lo : 2 ^ n ≤ S.card) (hi : S.card ≤ 2 ^ n * 2 ^ allowance n)
    (he : (2 ^ n) ^ 3 ≤ (2 ^ allowance n) ^ 10 * ∑ a, (s a).card) :
    ∃ (F : Finset S) (x g : Bits n → Bits n),
      2 ^ (n - fine n) ≤ F.card ∧ (∀ a ∈ F, (s a).Nonempty) ∧
      Unions (generated M F) (loss n) ∧
      (∀ z, ∃ a ∈ F, a.val = (x z, g z)) ∧
      (∑ s, (Nearest.hamming s (x s) : ℝ)) ≤
        (Fintype.card (Bits n) : ℝ) * delta * n := by
  have hd := h.dense (by simpa using ht) (by simpa [space] using lo)
    (by simpa [space] using hi) (by simpa [space] using he)
  rw [Fintype.card_fin] at hd
  obtain ⟨F, hf, ha, hi, hu⟩ := hd
  obtain ⟨x, g, hg, hr⟩ := Splice.extend hf hi
  exact ⟨F, x, g, hf, ha, hu, hg, hr⟩

end SuperlinearMcsp.Splice
