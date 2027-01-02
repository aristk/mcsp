/-
Copyright (c) 2027 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.ShallowFormula

/-!
# Balanced shallow combinations of a finite family of formulas
-/

noncomputable section

namespace SuperlinearMcsp.Shallow

open scoped Classical

variable {α : Type}

/-- OR a power-of-two family by splitting it into equal halves at every level. -/
def balancedJoin : (l : ℕ) → (Fin (2 ^ l) → α → Bool) → α → Bool
  | 0, f, x => f ⟨0, by decide⟩ x
  | l + 1, f, x =>
    let m := 2 ^ l
    let h : m + m = 2 ^ (l + 1) := by simp [m, Nat.pow_succ]; omega
    let g : Fin (m + m) → α → Bool := fun i => f (Fin.cast h i)
    balancedJoin l (fun i => g (Fin.castAdd m i)) x ||
      balancedJoin l (fun i => g (Fin.natAdd m i)) x

private theorem exists_fin_add {m n : ℕ} (f : Fin (m + n) → α → Bool) (x : α) :
    (∃ i, f i x = true) ↔
      (∃ i : Fin m, f (Fin.castAdd n i) x = true) ∨
      (∃ j : Fin n, f (Fin.natAdd m j) x = true) := by
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.addCases with
    | left j => exact Or.inl ⟨j, hi⟩
    | right j => exact Or.inr ⟨j, hi⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd n i, hi⟩
    · exact ⟨Fin.natAdd m j, hj⟩

theorem balancedJoin_eq_exists (l : ℕ) (f : Fin (2 ^ l) → α → Bool) (x : α) :
    balancedJoin l f x = decide (∃ i, f i x = true) := by
  induction l with
  | zero =>
    simp [balancedJoin]
  | succ l ih =>
    let m := 2 ^ l
    have h : m + m = 2 ^ (l + 1) := by simp [m, Nat.pow_succ]; omega
    let g : Fin (m + m) → α → Bool := fun i => f (Fin.cast h i)
    have hleft := ih (fun i => g (Fin.castAdd m i))
    have hright := ih (fun i => g (Fin.natAdd m i))
    have hsplit := exists_fin_add g x
    calc
      balancedJoin (l + 1) f x =
          (decide (∃ i : Fin m, g (Fin.castAdd m i) x = true) ||
            decide (∃ i : Fin m, g (Fin.natAdd m i) x = true)) := by
        change
          (balancedJoin l (fun i => g (Fin.castAdd m i)) x ||
            balancedJoin l (fun i => g (Fin.natAdd m i)) x) = _
        rw [hleft, hright]
      _ = decide (∃ i : Fin (m + m), g i x = true) := by
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact hsplit.symm
      _ = decide (∃ i : Fin (2 ^ (l + 1)), f i x = true) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨Fin.cast h i, hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨Fin.cast h.symm i, by simpa [g] using hi⟩

theorem balancedJoin_ready {P : (α → Bool) → Prop} (l : ℕ)
    (f : Fin (2 ^ l) → α → Bool) (d : ℕ)
    (hf : ∀ i, Ready P (f i) d) : Ready P (balancedJoin l f) (d + l) := by
  induction l generalizing d with
  | zero =>
    simpa [balancedJoin] using hf ⟨0, by decide⟩
  | succ l ih =>
    let m := 2 ^ l
    have h : m + m = 2 ^ (l + 1) := by simp [m, Nat.pow_succ]; omega
    let g : Fin (m + m) → α → Bool := fun i => f (Fin.cast h i)
    have hleft : ∀ i, Ready P (g (Fin.castAdd m i)) d := fun i => hf _
    have hright : ∀ i, Ready P (g (Fin.natAdd m i)) d := fun i => hf _
    have h₀ := ih (fun i => g (Fin.castAdd m i)) d hleft
    have h₁ := ih (fun i => g (Fin.natAdd m i)) d hright
    simpa [balancedJoin, Nat.add_assoc] using h₀.boolOr h₁

theorem Ready.any_of_card {ι : Type} [Fintype ι] {P : (α → Bool) → Prop} {d l : ℕ}
    (f : ι → α → Bool) (hc : Fintype.card ι ≤ 2 ^ l)
    (hf : ∀ i, Ready P (f i) d) :
    Ready P (fun x ↦ decide (∃ i, f i x = true)) (d + l) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let pad : Fin (2 ^ l) → α → Bool := fun j =>
    if hj : j.val < Fintype.card ι then f (e.symm ⟨j.val, hj⟩) else fun _ => false
  have hpad : ∀ j, Ready P (pad j) d := by
    intro j
    by_cases hj : j.val < Fintype.card ι
    · simpa [pad, hj] using hf (e.symm ⟨j.val, hj⟩)
    · simpa [pad, hj] using (Ready.const false).mono (Nat.zero_le d)
  have htree := balancedJoin_ready l pad d hpad
  apply Ready.congr htree
  intro x
  rw [balancedJoin_eq_exists]
  have hpadExists : (∃ j : Fin (2 ^ l), pad j x = true) ↔
      ∃ i : ι, f i x = true := by
    constructor
    · rintro ⟨j, hj⟩
      by_cases hbound : j.val < Fintype.card ι
      · refine ⟨e.symm ⟨j.val, hbound⟩, ?_⟩
        simpa [pad, hbound] using hj
      · simp [pad, hbound] at hj
    · rintro ⟨i, hi⟩
      let j : Fin (2 ^ l) := Fin.castLE hc (e i)
      have hj : j.val < Fintype.card ι := by simp [j]
      refine ⟨j, ?_⟩
      simpa [pad, j, hj, e] using hi
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact hpadExists

/-- AND a power-of-two family by splitting it into equal halves at every level. -/
def balancedAll : (l : ℕ) → (Fin (2 ^ l) → α → Bool) → α → Bool
  | 0, f, x => f ⟨0, by decide⟩ x
  | l + 1, f, x =>
    let m := 2 ^ l
    let h : m + m = 2 ^ (l + 1) := by simp [m, Nat.pow_succ]; omega
    let g : Fin (m + m) → α → Bool := fun i => f (Fin.cast h i)
    balancedAll l (fun i => g (Fin.castAdd m i)) x &&
      balancedAll l (fun i => g (Fin.natAdd m i)) x

private theorem forall_fin_add {m n : ℕ} (f : Fin (m + n) → α → Bool) (x : α) :
    (∀ i, f i x = true) ↔
      (∀ i : Fin m, f (Fin.castAdd n i) x = true) ∧
      (∀ j : Fin n, f (Fin.natAdd m j) x = true) := by
  constructor
  · intro h
    exact ⟨fun i => h _, fun j => h _⟩
  · rintro ⟨hl, hr⟩ i
    cases i using Fin.addCases with
    | left j => exact hl j
    | right j => exact hr j

theorem balancedAll_eq_forall (l : ℕ) (f : Fin (2 ^ l) → α → Bool) (x : α) :
    balancedAll l f x = decide (∀ i, f i x = true) := by
  induction l with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp only [balancedAll, decide_eq_true_eq]
    constructor
    · intro h i
      fin_cases i
      exact h
    · intro h
      exact h ⟨0, by decide⟩
  | succ l ih =>
    let m := 2 ^ l
    have h : m + m = 2 ^ (l + 1) := by simp [m, Nat.pow_succ]; omega
    let g : Fin (m + m) → α → Bool := fun i => f (Fin.cast h i)
    have hleft := ih (fun i => g (Fin.castAdd m i))
    have hright := ih (fun i => g (Fin.natAdd m i))
    have hcast : (∀ i : Fin (m + m), g i x = true) ↔
        ∀ i : Fin (2 ^ (l + 1)), f i x = true := by
      constructor
      · intro hg i
        simpa [g] using hg (Fin.cast h.symm i)
      · intro hf' i
        simpa [g] using hf' (Fin.cast h i)
    calc
      balancedAll (l + 1) f x =
          (balancedAll l (fun i => g (Fin.castAdd m i)) x &&
            balancedAll l (fun i => g (Fin.natAdd m i)) x) := rfl
      _ = decide (∀ i : Fin (2 ^ (l + 1)), f i x = true) := by
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, hleft, hright]
        simp only [decide_eq_true_eq]
        exact (forall_fin_add g x).symm.trans hcast

theorem balancedAll_ready {P : (α → Bool) → Prop} (l : ℕ)
    (f : Fin (2 ^ l) → α → Bool) (d : ℕ)
    (hf : ∀ i, Ready P (f i) d) : Ready P (balancedAll l f) (d + l) := by
  induction l generalizing d with
  | zero =>
    simpa [balancedAll] using hf ⟨0, by decide⟩
  | succ l ih =>
    let m := 2 ^ l
    have h : m + m = 2 ^ (l + 1) := by simp [m, Nat.pow_succ]; omega
    let g : Fin (m + m) → α → Bool := fun i => f (Fin.cast h i)
    have hleft : ∀ i, Ready P (g (Fin.castAdd m i)) d := fun i => hf _
    have hright : ∀ i, Ready P (g (Fin.natAdd m i)) d := fun i => hf _
    have h₀ := ih (fun i => g (Fin.castAdd m i)) d hleft
    have h₁ := ih (fun i => g (Fin.natAdd m i)) d hright
    simpa [balancedAll, Nat.add_assoc] using h₀.boolAnd h₁

/-- Test a padded list of signed input bits with a balanced conjunction tree. -/
theorem Ready.eq_bits {P : (α → Bool) → Prop} {m l : ℕ}
    (f : Fin m → α → Bool) (b : Fin m → Bool)
    (hl : 1 ≤ l) (hc : m ≤ 2 ^ l) (hf : ∀ i, P (f i)) :
    Ready P (fun x ↦ decide ((fun i ↦ f i x) = b)) l := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  let M := 2 ^ q
  have hpow : M + M = 2 ^ (q + 1) := by
    simp [M, Nat.pow_succ]
    omega
  have hcard : m ≤ M + M := by rw [hpow]; exact hc
  let pad : Fin (M + M) → α → Bool := fun j =>
    if hj : j.val < m then f ⟨j.val, hj⟩ else fun _ => false
  let expected : Fin (M + M) → Bool := fun j =>
    if hj : j.val < m then b ⟨j.val, hj⟩ else false
  let pair : Fin M → α → Bool := fun j x =>
    (decide (pad (Fin.castAdd M j) x = expected (Fin.castAdd M j)) &&
      decide (pad (Fin.natAdd M j) x = expected (Fin.natAdd M j)))
  have hpad : ∀ j, Ready P (pad j) 0 := by
    intro j
    by_cases hj : j.val < m
    · simpa [pad, hj] using Ready.input (hf ⟨j.val, hj⟩)
    · simpa [pad, hj] using (Ready.const false)
  have hpairs : ∀ j, Ready P (pair j) 1 := by
    intro j
    refine Ready.gate (fun a c =>
      decide (a = expected (Fin.castAdd M j)) &&
        decide (c = expected (Fin.natAdd M j))) ?_ ?_
    · exact hpad _
    · exact hpad _
  have htree : Ready P (balancedAll q pair) (1 + q) :=
    balancedAll_ready q pair 1 hpairs
  have hsem (x : α) :
      (∀ j : Fin M, pair j x = true) ↔
        ∀ j : Fin (M + M), pad j x = expected j := by
    constructor
    · intro h j
      cases j using Fin.addCases with
      | left i =>
        have hparts :
            pad (Fin.castAdd M i) x = expected (Fin.castAdd M i) ∧
              pad (Fin.natAdd M i) x = expected (Fin.natAdd M i) := by
          simpa [pair, Bool.and_eq_true, decide_eq_true_eq] using h i
        simpa using hparts.1
      | right i =>
        have hparts :
            pad (Fin.castAdd M i) x = expected (Fin.castAdd M i) ∧
              pad (Fin.natAdd M i) x = expected (Fin.natAdd M i) := by
          simpa [pair, Bool.and_eq_true, decide_eq_true_eq] using h i
        simpa using hparts.2
    · intro h j
      have hleft := h (Fin.castAdd M j)
      have hright := h (Fin.natAdd M j)
      simpa [pair, Bool.and_eq_true, decide_eq_true_eq] using And.intro hleft hright
  have hpadAll (x : α) :
      (∀ j : Fin (M + M), pad j x = expected j) ↔
        ∀ i : Fin m, f i x = b i := by
    constructor
    · intro h i
      have h' := h (Fin.castLE hcard i)
      simpa [pad, expected] using h'
    · intro h j
      by_cases hj : j.val < m
      · simpa [pad, expected, hj] using h ⟨j.val, hj⟩
      · simp [pad, expected, hj]
  have hresult (x : α) :
      balancedAll q pair x = decide ((fun i ↦ f i x) = b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [balancedAll_eq_forall, decide_eq_true_eq, funext_iff]
    exact (hsem x).trans (hpadAll x)
  have htree' : Ready P (balancedAll q pair) (q + 1) := by
    simpa [Nat.add_comm] using htree
  apply Ready.congr htree'
  intro x
  exact hresult x

end SuperlinearMcsp.Shallow

end
