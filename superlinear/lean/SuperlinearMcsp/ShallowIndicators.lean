/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowBatch
import SuperlinearMcsp.ShallowBalanced

/-!
# Sharing the two halves of all row indicators
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open Research.B2 Filler
open scoped Classical

variable {h n a b c r : ℕ} {A : Wires n}

def indicator (f : Fin h → Table n) (u : Bits h) : Table n :=
  fun x ↦ decide ((fun i ↦ f i x) = u)

private theorem halves (s : Bank A c) (f : Fin (a+b) → Table n)
    (left : ∀ u, Make A (indicator (fun i ↦ f (Fin.castAdd b i)) u) r (2^r))
    (right : ∀ u, Make A (indicator (fun i ↦ f (Fin.natAdd a i)) u) r (2^r)) :
    Bank (family (indicator f) (r+1) ∪ A)
      (c + 2^a*2^r + 2^b*2^r + 2^(a+b)) := by
  let L : Fin a → Table n := fun i ↦ f (Fin.castAdd b i)
  let R : Fin b → Table n := fun i ↦ f (Fin.natAdd a i)
  let A₁ := family (indicator L) r ∪ A
  let A₂ := family (indicator R) r ∪ A₁
  have h₁ : Bank A₁ (c + 2^a*2^r) := by
    simpa [Bits] using s.many (indicator L) left
  have h₂ : Bank A₂ (c + 2^a*2^r + 2^b*2^r) := by
    have aux (u : Bits b) : Make A₁ (indicator R u) r (2^r) :=
      fun _ _ hab hh ↦ right u (Set.subset_union_right.trans hab) hh
    simpa [Bits] using h₁.many (indicator R) aux
  have mk (u : Bits (a+b)) : Make A₂ (indicator f u) (r+1) 1 := by
    let l := fun i ↦ u (Fin.castAdd b i)
    let w := fun i ↦ u (Fin.natAdd a i)
    have hl : (indicator L l,r) ∈ A₂ := Or.inr (Or.inl (mem_family _ _ _))
    have hr : (indicator R w,r) ∈ A₂ := Or.inl (mem_family _ _ _)
    refine (Make.gate (· && ·) (Make.input hl) (Make.input hr)).congr ?_
    intro x
    rw [Bool.eq_iff_iff]
    simp only [indicator,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨hl',hr'⟩
      funext i
      exact Fin.addCases (fun j ↦ congrFun hl' j) (fun j ↦ congrFun hr' j) i
    · intro he
      exact ⟨funext fun i ↦ congrFun he (Fin.castAdd b i),
        funext fun i ↦ congrFun he (Fin.natAdd a i)⟩
  have ht := h₂.many _ mk
  refine ht.weaken (Set.union_subset_union_right _
    (Set.subset_union_right.trans Set.subset_union_right)) ?_
  simp [Bits]

/-- Splitting in the middle makes the cost of each bank of partial
indicators at most a quarter of the total number of rows. -/
theorem Bank.indicators (s : Bank A c) (f : Fin h → Table n)
    (hb : 2*r+4 ≤ h)
    (hr : 1 ≤ r) (ha : h ≤ 2^r) (hf : ∀ i, (f i,0) ∈ A) :
    Bank (family (indicator f) (r+1) ∪ A) (c+2*2^h) := by
  have parts (m : ℕ) (g : Fin m → Table n) (hm : m ≤ h) (hg : ∀ i, (g i,0) ∈ A)
      (u : Bits m) : Ready (fun t ↦ (t,0) ∈ A) (indicator g u) r :=
    Ready.eq_bits g u hr (hm.trans ha) hg
  obtain ⟨a,b,rfl,hl,hr⟩ : ∃ a b, h = a+b ∧ r+2 ≤ a ∧ r+2 ≤ b :=
    ⟨h/2,h-h/2,by omega,by omega,by omega⟩
  have he := halves (r := r) s f
    (fun u ↦ (parts a _ (by omega) (fun i ↦ hf (Fin.castAdd b i)) u).make)
    (fun u ↦ (parts b _ (by omega) (fun i ↦ hf (Fin.natAdd a i)) u).make)
  refine he.weaken (Set.Subset.refl _) ?_
  have e₁ : 2^a*2^r*4 ≤ 2^(a+b) := by
    rw [← pow_add,show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e₂ : 2^b*2^r*4 ≤ 2^(a+b) := by
    rw [← pow_add,show 4 = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end SuperlinearMcsp.Shallow
