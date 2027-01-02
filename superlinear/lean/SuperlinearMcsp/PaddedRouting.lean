/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Simplex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity of the padded cost and integrality of all slot widths

For an ordinary slot the load is one sum of route amounts. For a uniform leg
each slot must support the largest demand among a finite family of ordered
pairs, times the prescribed multiplicity. We model both by a maximum of
nonnegative integer linear forms. For ordinary slots repeat one form.
-/

noncomputable section

namespace SuperlinearMcsp.PaddedRouting

open Finset

abbrev Usage (E J B I : Type*) := E → J → B → Option I → ℕ
abbrev Plan (B I : Type*) := B → Option I → ℝ

variable {E J B I : Type*} [Fintype B] [Fintype I] [Fintype J] [Nonempty J]

def load (u : Usage E J B I) (e : E) (j : J) (x : Plan B I) :=
  ∑ b, ∑ i, (u e j b i : ℝ) * x b i

def width (u : Usage E J B I) (e : E) (x : Plan B I) :=
  univ.sup' univ_nonempty (fun j ↦ load u e j x)

def bits (u : Usage E J B I) (e : E) (q : B → Option I → ℕ) :=
  univ.sup' univ_nonempty (fun j ↦ ∑ b, ∑ i, u e j b i * q b i)

theorem padded (u : Usage E J B I) (e : E) (q : B → Option I → ℕ) (j : J) :
    (∑ b, ∑ i, u e j b i * q b i) ≤ bits u e q :=
  le_sup' (fun j ↦ ∑ b, ∑ i, u e j b i * q b i) (mem_univ j)

theorem scale (u : Usage E J B I) (e : E) (q : B → Option I → ℕ) (M : ℕ) :
    width u e (fun b i ↦ (q b i : ℝ) / M) = (bits u e q : ℝ) / M := by
  let z := fun j ↦ ∑ b, ∑ i, u e j b i * q b i
  have he (j : J) : load u e j (fun b i ↦ (q b i : ℝ) / M) = (z j : ℝ) / M := by
    simp only [load, z, Nat.cast_sum, Nat.cast_mul, div_eq_mul_inv, ← mul_assoc, ← sum_mul]
  apply le_antisymm
  · apply sup'_le
    intro j _
    rw [he]
    exact div_le_div_of_nonneg_right (by exact_mod_cast padded u e q j) (by positivity)
  · obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup' univ_nonempty z
    rw [bits, show univ.sup' univ_nonempty z = z j from hj', ← he]
    exact le_sup' (fun j ↦ load u e j (fun b i ↦ (q b i : ℝ) / M)) hj

omit [Fintype J] [Nonempty J] in
theorem load_continuous (u : Usage E J B I) (e : E) (j : J) :
    Continuous (load u e j) := by
  unfold load
  apply continuous_finsetSum
  intro b _
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul ((continuous_apply i).comp (continuous_apply b))

theorem width_continuous (u : Usage E J B I) (e : E) : Continuous (width u e) := by
  have h := Continuous.finset_sup' (f := load u e) univ_nonempty
    (fun j _ ↦ load_continuous u e j)
  have he : univ.sup' univ_nonempty (load u e) = width u e := by
    funext x
    exact Finset.sup'_apply ..
  rwa [he] at h

variable [Fintype E]

def cost (β : ℝ) (u : Usage E J B I) (x : Plan B I) :=
  ∑ e, width u e x ^ β

theorem cost_continuous {β : ℝ} (hb : 0 ≤ β) (u : Usage E J B I) :
    Continuous (cost β u) := by
  unfold cost
  apply continuous_finsetSum
  intro e _
  exact (Real.continuous_rpow_const hb).comp (width_continuous u e)

/-- One M works for all matrices. Demands and padded slot widths are integers
in units of 1/M and all normalized power costs meet the doubled bound. -/
theorem discrete {A : Type*} [Finite A] {D : ℕ} (hD : 0 < D) {β : ℝ} (hβ : 0 ≤ β)
    {T : A → Type*} [∀ a, Fintype (T a)] (u : (a : A) → Usage E J B (T a))
    (target : A → B → ℕ) (x : (a : A) → Plan B (T a))
    (hx : ∀ a b i, 0 ≤ x a b i)
    (hs : ∀ a b, ∑ i, x a b i = (target a b : ℝ) / ↑(D ^ 2 : ℕ))
    (bound : A → ℝ) (hpos : ∀ a, 0 < bound a)
    (hc : ∀ a, cost β (u a) (x a) ≤ bound a) :
    ∃ M : ℕ, 0 < M ∧ D ^ 2 ∣ M ∧ ∃ q : (a : A) → B → Option (T a) → ℕ,
      (∀ a b, (∑ i, q a b i) * D ^ 2 = target a b * M) ∧
      ∀ a, (∑ e, ((bits (u a) e (q a) : ℝ) / M) ^ β) ≤ 2 * bound a := by
  obtain ⟨M, hp, hd, q, ht, he⟩ := Simplex.simultaneous (J := T)
    (grid := D ^ 2) (by positivity)
    target x hx hs (fun a ↦ cost β (u a)) bound
    (fun a ↦ (cost_continuous hβ (u a)).continuousAt) hpos hc
  refine ⟨M, hp, hd, q, ht, fun a ↦ ?_⟩
  simpa only [cost, scale] using he a

end SuperlinearMcsp.PaddedRouting
