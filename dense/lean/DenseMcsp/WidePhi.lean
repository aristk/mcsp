/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import Research.Circuits.MultiLookup
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

set_option linter.unusedSectionVars false

/-!
# The selector formula `Φ` of the wide lookup

A complete binary tree of height `h` with one variable at each leaf. At each internal vertex with
child values `X, Y`, two fresh control variables `u₀, u₁` are added and the vertex computes
`(X ∧ u₀) ∨ (Y ∧ u₁)`. The positions of the inputs are `Pos h`. A position has a *class*: the
leaves form class `0`; at each height `i ≥ 1` the left controls form class `2i - 1` and the right
controls class `2i`. Any one position can be selected by fixing one constant per other class
(`phi_select`).
-/

namespace DenseMcsp

open Research.B2 Research.LookupBank

/-- Input positions of `Φ` of height `h`. -/
def Pos : ℕ → Type
  | 0 => Unit
  | h + 1 => (Pos h ⊕ Pos h) ⊕ Bool

instance posFintype : ∀ h, Fintype (Pos h)
  | 0 => inferInstanceAs (Fintype Unit)
  | h + 1 => by
      haveI := posFintype h
      exact inferInstanceAs (Fintype ((Pos h ⊕ Pos h) ⊕ Bool))

instance posDecEq : ∀ h, DecidableEq (Pos h)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | h + 1 => by
      haveI := posDecEq h
      exact inferInstanceAs (DecidableEq ((Pos h ⊕ Pos h) ⊕ Bool))

theorem card_Pos (h : ℕ) : Fintype.card (Pos h) + 2 = 3 * 2 ^ h := by
  induction h with
  | zero => show Fintype.card Unit + 2 = 3 * 2 ^ 0; simp
  | succ h ih =>
    show Fintype.card ((Pos h ⊕ Pos h) ⊕ Bool) + 2 = 3 * 2 ^ (h + 1)
    simp only [Fintype.card_sum, Fintype.card_bool]
    rw [pow_succ]; omega

/-- The formula `Φ`. -/
def phi : ∀ h, (Pos h → Bool) → Bool
  | 0, σ => σ ()
  | h + 1, σ =>
      (phi h (fun π => σ (Sum.inl (Sum.inl π))) && σ (Sum.inr true)) ||
      (phi h (fun π => σ (Sum.inl (Sum.inr π))) && σ (Sum.inr false))

/-- The class of a position. -/
def cls : ∀ h, Pos h → ℕ
  | 0, _ => 0
  | h + 1, Sum.inl (Sum.inl π) => cls h π
  | h + 1, Sum.inl (Sum.inr π) => cls h π
  | h + 1, Sum.inr true => 2 * h + 1
  | h + 1, Sum.inr false => 2 * h + 2

theorem cls_lt : ∀ h (π : Pos h), cls h π < 2 * h + 1
  | 0, _ => by simp [cls]
  | h + 1, Sum.inl (Sum.inl π) => by have := cls_lt h π; simp only [cls]; omega
  | h + 1, Sum.inl (Sum.inr π) => by have := cls_lt h π; simp only [cls]; omega
  | h + 1, Sum.inr true => by simp [cls]
  | h + 1, Sum.inr false => by simp [cls]; omega

/-- The height of a class. -/
def hgt (k : ℕ) : ℕ := (k + 1) / 2

/-- `Φ` of all-ones inputs is one. -/
theorem phi_ones : ∀ h, phi h (fun _ => true) = true
  | 0 => rfl
  | h + 1 => by simp [phi, phi_ones h]

/-- Selection: for every position `π₀` there are constants `c` for the classes such that, whenever
all positions of other classes carry their constant, `Φ` returns the value at `π₀`. -/
theorem phi_select : ∀ h (π₀ : Pos h), ∃ c : ℕ → Bool, ∀ σ : Pos h → Bool,
    (∀ π, cls h π ≠ cls h π₀ → σ π = c (cls h π)) → phi h σ = σ π₀
  | 0, π₀ => ⟨fun _ => false, fun σ _ => by cases π₀; rfl⟩
  | h + 1, Sum.inl (Sum.inl π₀) => by
      obtain ⟨c, hc⟩ := phi_select h π₀
      refine ⟨fun k => if k = 2 * h + 1 then true else if k = 2 * h + 2 then false else c k, ?_⟩
      intro σ hσ
      have h1 : phi h (fun π => σ (Sum.inl (Sum.inl π))) = σ (Sum.inl (Sum.inl π₀)) := by
        apply hc
        intro π hπ
        have := hσ (Sum.inl (Sum.inl π)) (by simpa [cls] using hπ)
        have hlt := cls_lt h π
        rw [this]
        simp [cls, show cls h π ≠ 2 * h + 1 by omega, show cls h π ≠ 2 * h + 2 by omega]
      have h2 : σ (Sum.inr true) = true := by
        have := hσ (Sum.inr true) (by have := cls_lt h π₀; simp [cls]; omega)
        simpa [cls] using this
      have h3 : σ (Sum.inr false) = false := by
        have := hσ (Sum.inr false) (by have := cls_lt h π₀; simp [cls]; omega)
        simpa [cls] using this
      simp [phi, h1, h2, h3]
  | h + 1, Sum.inl (Sum.inr π₀) => by
      obtain ⟨c, hc⟩ := phi_select h π₀
      refine ⟨fun k => if k = 2 * h + 1 then false else if k = 2 * h + 2 then true else c k, ?_⟩
      intro σ hσ
      have h1 : phi h (fun π => σ (Sum.inl (Sum.inr π))) = σ (Sum.inl (Sum.inr π₀)) := by
        apply hc
        intro π hπ
        have := hσ (Sum.inl (Sum.inr π)) (by simpa [cls] using hπ)
        have hlt := cls_lt h π
        rw [this]
        simp [cls, show cls h π ≠ 2 * h + 1 by omega, show cls h π ≠ 2 * h + 2 by omega]
      have h2 : σ (Sum.inr true) = false := by
        have := hσ (Sum.inr true) (by have := cls_lt h π₀; simp [cls]; omega)
        simpa [cls] using this
      have h3 : σ (Sum.inr false) = true := by
        have := hσ (Sum.inr false) (by have := cls_lt h π₀; simp [cls]; omega)
        simpa [cls] using this
      simp [phi, h1, h2, h3]
  | h + 1, Sum.inr true => by
      refine ⟨fun k => if k = 2 * h + 2 then false else true, ?_⟩
      intro σ hσ
      have h1 : phi h (fun π => σ (Sum.inl (Sum.inl π))) = true := by
        have : (fun π => σ (Sum.inl (Sum.inl π))) = fun _ => true := by
          funext π
          have hlt := cls_lt h π
          have := hσ (Sum.inl (Sum.inl π)) (by simp [cls]; omega)
          rw [this]
          simp [cls, show cls h π ≠ 2 * h + 2 by omega]
        rw [this]; exact phi_ones h
      have h3 : σ (Sum.inr false) = false := by
        have := hσ (Sum.inr false) (by simp [cls])
        simpa [cls] using this
      simp [phi, h1, h3]
  | h + 1, Sum.inr false => by
      refine ⟨fun k => if k = 2 * h + 1 then false else true, ?_⟩
      intro σ hσ
      have h1 : phi h (fun π => σ (Sum.inl (Sum.inr π))) = true := by
        have : (fun π => σ (Sum.inl (Sum.inr π))) = fun _ => true := by
          funext π
          have hlt := cls_lt h π
          have := hσ (Sum.inl (Sum.inr π)) (by simp [cls]; omega)
          rw [this]
          simp [cls, show cls h π ≠ 2 * h + 1 by omega]
        rw [this]; exact phi_ones h
      have h2 : σ (Sum.inr true) = false := by
        have := hσ (Sum.inr true) (by simp [cls])
        simpa [cls] using this
      simp [phi, h1, h2]

/-- A copy of `Φ` over given input tables costs `P - 1 = 3 (2^h - 1)` gates. -/
theorem phi_store {n : ℕ} : ∀ (h : ℕ) {A : Set (Table n)} {k : ℕ}, Store A k →
    ∀ (g : Pos h → Table n), (∀ π, g π ∈ A) →
      Store (insert (fun x => phi h (fun π => g π x)) A) (k + (3 * 2 ^ h - 3))
  | 0, A, k, hs, g, hg => by
      have e : (fun x => phi 0 (fun π => g π x)) = g () := rfl
      rw [e]
      exact hs.keep (Set.insert_subset (hg ()) (Set.Subset.refl _)) (by simp)
  | h + 1, A, k, hs, g, hg => by
      have s1 := phi_store h hs (fun π => g (Sum.inl (Sum.inl π))) (fun π => hg _)
      have s2 := phi_store h s1 (fun π => g (Sum.inl (Sum.inr π)))
        (fun π => Set.mem_insert_of_mem _ (hg _))
      set Φ₁ : Table n := fun x => phi h (fun π => g (Sum.inl (Sum.inl π)) x) with hΦ₁
      set Φ₂ : Table n := fun x => phi h (fun π => g (Sum.inl (Sum.inr π)) x) with hΦ₂
      have a1 := s2.gate (fun a b => a && b) (f := Φ₁) (g := g (Sum.inr true))
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hg _)))
      have a2 := a1.gate (fun a b => a && b) (f := Φ₂) (g := g (Sum.inr false))
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hg _))))
      have a3 := a2.gate (fun a b => a || b)
        (f := fun x => Φ₁ x && g (Sum.inr true) x) (g := fun x => Φ₂ x && g (Sum.inr false) x)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
      have hp : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      refine a3.keep ?_ (by rw [pow_succ]; omega)
      rintro f (rfl | hf)
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hf))))

end DenseMcsp
