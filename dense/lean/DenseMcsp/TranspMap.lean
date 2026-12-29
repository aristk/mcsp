/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.CodeFamily
import Mathlib.Data.Fin.Tuple.Basic

set_option linter.unusedSectionVars false

/-!
# Transposed maps of additive maps over `𝔽₂`
-/

namespace DenseMcsp

open Finset

/-- The transpose of a map, read off its action on the standard basis. -/
def transp {a N : ℕ} (E : (Fin a → ZMod 2) → (Fin N → ZMod 2)) : (Fin N → ZMod 2) → (Fin a → ZMod 2) :=
  fun y i => ∑ k, E (Pi.single i 1) k * y k

/-- Additive maps over `𝔽₂` are determined by the basis images. -/
theorem add_map_basis {a N : ℕ} (E : (Fin a → ZMod 2) → (Fin N → ZMod 2))
    (hE : ∀ x y, E (x + y) = E x + E y) (x : Fin a → ZMod 2) (k : Fin N) :
    E x k = ∑ j, x j * E (Pi.single j 1) k := by
  let f : (Fin a → ZMod 2) →+ (Fin N → ZMod 2) := AddMonoidHom.mk' E hE
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin a → ZMod 2) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have h1 : E x = ∑ j, x j • E (Pi.single j 1) := by
    have hc : ∀ j, E (x j • (Pi.single j 1 : Fin a → ZMod 2)) = x j • E (Pi.single j 1) := by
      intro j
      have h01 : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
      rcases h01 (x j) with h | h
      · simp [h, show E 0 = 0 from map_zero f]
      · simp [h]
    conv_lhs => rw [hx]
    show f (∑ j, x j • (Pi.single j 1 : Fin a → ZMod 2)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hc j
  rw [h1]
  simp [Finset.sum_apply]

theorem transp_comp {a m N : ℕ} (G : (Fin a → ZMod 2) → (Fin m → ZMod 2))
    (F : (Fin m → ZMod 2) → (Fin N → ZMod 2)) (hF : ∀ x y, F (x + y) = F x + F y)
    (y : Fin N → ZMod 2) : transp (F ∘ G) y = transp G (transp F y) := by
  funext i
  simp only [transp, Function.comp]
  have : ∀ k, F (G (Pi.single i 1)) k = ∑ j, G (Pi.single i 1) j * F (Pi.single j 1) k :=
    fun k => add_map_basis F hF _ k
  simp only [this, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem transp_append {a m : ℕ} (H : (Fin a → ZMod 2) → (Fin m → ZMod 2)) :
    transp (fun x : Fin a → ZMod 2 => Fin.append x (H x)) =
      appendT (transp H) := by
  funext w i
  simp only [transp, appendT]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  simp [Pi.single_apply]

end DenseMcsp
