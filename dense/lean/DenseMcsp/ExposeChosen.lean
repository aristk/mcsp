/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import DenseMcsp.ExposeLits

set_option linter.unusedSectionVars false

/-!
# The chosen gate (thirteenth part of `expose`)

Scan the nodes in order and stop at the first private gate, ordinary XOR with at least two
readers, or ordinary AND. If the output is not affine on the cell, the scan stops, and every
node before the chosen one is a source, a copy, or a single-use XOR gate, so that
`exists_tree` applies below it.
-/

namespace DenseMcsp

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A node at which the scan stops. -/
def Special (P : Plan ι) (j : ℕ) : Prop :=
  (∃ op a f, P.node j = .priv op a f) ∨
    ∃ op u w, P.node j = .gate op u w ∧ (AndOp op ∨ (XorOp op ∧ ¬ AtMostOneReader P j))

section chosen

variable {E : System ι} {φ : (ι → Bool) → Bool} {P : Plan ι}

/-- If the output is not affine, there is a first node at which the scan stops. -/
theorem exists_chosen (hM : Minimal E φ P) (hnf : ¬ P.Final E) :
    ∃ k < P.len, Special P k ∧ ∀ j < k, ¬ Special P j := by
  classical
  have hex : ∃ k, k < P.len ∧ Special P k := by
    obtain ⟨k, hk, h⟩ := hM.exists_and_priv hnf
    rcases h with h | ⟨op, u, w, hn, ha⟩
    · exact ⟨k, hk, Or.inl h⟩
    · exact ⟨k, hk, Or.inr ⟨op, u, w, hn, Or.inl ha⟩⟩
  have h1 := Nat.find_spec hex
  refine ⟨Nat.find hex, h1.1, h1.2, fun j hj hs => ?_⟩
  have hjl : j < P.len := lt_trans hj h1.1
  exact Nat.find_min hex hj ⟨hjl, hs⟩

/-- A special node has a positive price. -/
theorem Special.cost_pos {k : ℕ} (h : Special P k) : 0 < (P.node k).cost := by
  rcases h with ⟨op, a, f, hn⟩ | ⟨op, u, w, hn, _⟩ <;> rw [hn] <;> simp [Instr.cost]

/-- The output does not read a node before the chosen one. -/
theorem out_not_before (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    {k : ℕ} (hk : k < P.len) (hs : Special P k) {j : ℕ} (hjk : j < k) :
    ∀ i, P.out.IsRef i → i ≠ j := by
  classical
  intro i hi hij
  let T : Finset ℕ := (range P.len).filter fun m => 0 < (P.node m).cost
  have hkT : k ∈ T := by simp [T, hk, hs.cost_pos]
  have hTne : T.Nonempty := ⟨k, hkT⟩
  have hmax := T.max'_mem hTne
  set m := T.max' hTne with hm
  have hmT := mem_filter.1 hmax
  have hml : m < P.len := mem_range.1 hmT.1
  have hkm : k ≤ m := T.le_max' k hkT
  rcases hM.no_dead hml hmT.2 with ⟨r, hr, hrm, hu⟩ | hout
  · exfalso
    have hrc : 0 < (P.node r).cost := by
      by_cases hl : (P.node r).isLit = true
      · rw [hz r hr hl] at hu; exact absurd hu (by simp [Instr.Uses, Lit.IsRef])
      · cases hn : P.node r with
        | source a => rw [hn] at hu; exact absurd hu (by simp [Instr.Uses])
        | gate o a b => simp [Instr.cost]
        | priv o a f => simp [Instr.cost]
        | lit a => rw [hn] at hl; simp [Instr.isLit] at hl
    have hrT : r ∈ T := by simp [T, hr, hrc]
    have h1 := T.le_max' r hrT
    have h2 := Instr.lt_of_uses (hM.1.1 r hr) hu
    omega
  · have : i = m := by
      cases hq : P.out with
      | const b => rw [hq] at hi; exact absurd hi (by simp [Lit.IsRef])
      | ref a b =>
        rw [hq] at hi hout
        simp only [Lit.IsRef] at hi hout
        omega
    omega

/-- Every node before the chosen one is a source, a copy or a single-use XOR gate. -/
theorem before_chosen (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    {k : ℕ} (hk : k < P.len) (hs : Special P k) (hmin : ∀ j < k, ¬ Special P j) :
    ∀ j < k, (P.node j).isLit = false → IsSrc P j ∨ SingleXor P j := by
  classical
  intro j hjk hnl
  have hjl : j < P.len := lt_trans hjk hk
  cases hn : P.node j with
  | source a => exact Or.inl ⟨a, hn⟩
  | lit a => rw [hn] at hnl; exact absurd hnl (by simp [Instr.isLit])
  | priv o a f => exact absurd (Or.inl ⟨o, a, f, hn⟩) (hmin j hjk)
  | gate op u w =>
    right
    have hcls := hM.gate_class hjl hn
    have hxor : XorOp op := by
      rcases hcls with h | h
      · exact h
      · exact absurd (Or.inr ⟨op, u, w, hn, Or.inl h⟩) (hmin j hjk)
    have hone : AtMostOneReader P j := by
      by_contra h
      exact hmin j hjk (Or.inr ⟨op, u, w, hn, Or.inr ⟨hxor, h⟩⟩)
    obtain ⟨p, q, s, t, hu, hw, hpq⟩ := hM.gate_args hjl hn
    subst hu; subst hw
    exact ⟨⟨op, p, q, s, t, hn, hxor, hpq⟩, hone, out_not_before hM hz hk hs hjk⟩

/-- Under every non-copy node below the chosen gate there is a tree. -/
theorem trees_below_chosen (hM : Minimal E φ P)
    (hz : ∀ j < P.len, (P.node j).isLit = true → P.node j = .lit (.const false))
    (hnr : ∀ j < P.len, ∀ z, (P.node j).Uses z → (P.node z).isLit = false)
    {k : ℕ} (hk : k < P.len) (hs : Special P k) (hmin : ∀ j < k, ¬ Special P j) :
    ∀ m < k, (P.node m).isLit = false → ∃ L I, TreeInv P m L I :=
  exists_tree hM.1 (before_chosen hM hz hk hs hmin) hk.le hnr

end chosen

end DenseMcsp
