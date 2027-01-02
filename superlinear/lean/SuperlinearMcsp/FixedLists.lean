/-
Copyright (c) 2026 Arist Kojevnikov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arist Kojevnikov
-/
import SuperlinearMcsp.Anchors
import SuperlinearMcsp.FourChoices

/-!
# Five prescribed lists and the count of erroneous records

Only four ordered triples of auxiliary pairs are needed for soundness.
Each triple uses both orders of the splices. The final two triples are
read after transposition, with their two right lists prescribed.
-/

noncomputable section

namespace SuperlinearMcsp.Records

open Finset Splice Neighbors Disagreements
open scoped Classical

variable {X K W : Type*}

structure Lists (X : Type*) where
  z₁ : Pair X
  z₂ : Pair X
  z₃ : Pair X
  z₄ : Pair X

def fixed (z : Lists X) : FourChoices.Quad (Cube X) :=
  (z.z₁.1, z.z₂.1, z.z₃.2, z.z₄.2)

def forward (e : X ≃ K × W) (u : Base X K) (z : Lists X) (j : K) :=
  basic e u j ∧ aligned e u.p z.z₁ j ∧ aligned e u.p z.z₂ j

def backward (e : X ≃ K × W) (u : Base X K) (z : Lists X) (i : K) :=
  aligned e u.a z.z₃.swap i ∧ aligned e u.a z.z₄.swap i

def errors [Fintype K] (e : X ≃ K × W) (u : Base X K) (z : Lists X) :=
  (univ.filter fun j ↦ ¬ forward e u z j).card +
  (univ.filter fun i ↦ ¬ backward e u z i).card

theorem error_count [Fintype K] (e : X ≃ K × W) (u : Base X K) (z : Lists X) :
    errors e u z ≤ (bad e u z.z₁).card + (bad e u z.z₂).card +
      ((bad e u.swap z.z₃.swap).card + (bad e u.swap z.z₄.swap).card) := by
  apply Nat.add_le_add
  · refine (card_le_card ?_).trans (card_union_le _ _)
    intro i hi
    by_cases h : valid e u z.z₁ i
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      exact fun he ↦ (mem_filter.mp hi).2 ⟨h.1, h.2, he.2⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  · refine (card_le_card ?_).trans (card_union_le _ _)
    intro i hi
    by_cases h : valid e u.swap z.z₃.swap i
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      exact fun he ↦ (mem_filter.mp hi).2 ⟨h.2, he.2⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)

variable [Fintype X] [DecidableEq X]

structure Accepts (S : Finset (Pair X)) (e : X ≃ K × W) (addr : K ↪ Binary W)
    (τ : Fin 48 → Equiv.Perm W) (code : Code (Binary W) W) (u : Base X K) (z : Lists X) :
    Prop where
  seed : u.seed ∈ S
  data : u.seed + u.data ∈ S
  first : Passes S (Masks e addr τ code u) z.z₁ z.z₂ z.z₃
  second : Passes S (Masks e addr τ code u) z.z₂ z.z₁ z.z₃
  third : Passes S (Masks e addr τ code u) z.z₃ z.z₄ z.z₁
  fourth : Passes S (Masks e addr τ code u) z.z₄ z.z₃ z.z₁

variable [Fintype K] {S : Finset (Pair X)} {e : X ≃ K × W} {addr : K ↪ Binary W}
  {τ : Fin 48 → Equiv.Perm W} {code : Code (Binary W) W} {u : Base X K} {z : Lists X}

def forbidden (S : Finset (Pair X)) (e : X ≃ K × W) (addr : K ↪ Binary W)
    (τ : Fin 48 → Equiv.Perm W) (code : Code (Binary W) W) (u : Base X K) :
    Fin 4 → Finset (Triple (Cube X)) :=
  let L := exceptional S e addr τ code u
  let R := exceptional (transpose S) e addr τ code u.swap
  ![L, L, R, R]

theorem Accepts.bound (h : Accepts S e addr τ code u z)
    (ha : ∀ i, (FourChoices.split (fixed z) i).1 ∉ forbidden S e addr τ code u i) :
    2 ^ 20 * errors e u z ≤ Fintype.card K := by
  have h₁ : 2 ^ 22 * (bad e u z.z₁).card < Fintype.card K :=
    Nat.lt_of_not_ge fun hb ↦ ha 0 (h.first.project hb)
  have h₂ : 2 ^ 22 * (bad e u z.z₂).card < Fintype.card K :=
    Nat.lt_of_not_ge fun hb ↦ ha 1 (h.second.project hb)
  have h₃ : 2 ^ 22 * (bad e u.swap z.z₃.swap).card < Fintype.card K :=
    Nat.lt_of_not_ge fun hb ↦ ha 2 (h.third.reverse.project hb)
  have h₄ : 2 ^ 22 * (bad e u.swap z.z₄.swap).card < Fintype.card K :=
    Nat.lt_of_not_ge fun hb ↦ ha 3 (h.fourth.reverse.project hb)
  have := error_count e u z
  omega

section Bounds

variable {n : ℕ} [Nonempty K] [Fintype W] [Nonempty W] [DecidableEq W] [DecidableEq K]

set_option exponentiation.threshold 300

theorem forbidden_small (rounds : Rounds n) (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : Separates code) (ht : 2 ^ 264 ≤ n) {R : Finset (Pair (Fin n))}
    (lo : 2 ^ n ≤ R.card) (hi : R.card ≤ 2 ^ n * 2 ^ allowance n)
    (e : Fin n ≃ K × W) (addr : K ↪ Binary W) (u : Base (Fin n) K) (i : Fin 4) :
    (2 ^ allowance n) ^ 10 * (forbidden R e addr τ code u i).card < (2 ^ n) ^ 3 := by
  have hl := rare rounds he hr hc ht lo hi e addr u
  have hr' := rare rounds he hr hc ht (R := transpose R)
    (by rwa [transpose_size]) (by rwa [transpose_size]) e addr u.swap
  fin_cases i
  · exact hl
  · exact hl
  · exact hr'
  · exact hr'

/-- The alphabet restriction is imposed only on the left data. The seed
and the four prescribed lists work for all other inputs simultaneously. -/
theorem sound (rounds : Rounds n) (he : Flow.Spreads τ) (hr : Rigid τ)
    (hc : Separates code) (ht : 2 ^ 264 ≤ n) {R : Finset (Pair (Fin n))}
    (lo : 2 ^ n ≤ R.card) (hi : R.card ≤ 2 ^ n * 2 ^ allowance n)
    (e : Fin n ≃ K × W) (addr : K ↪ Binary W) {A : Finset (Bits n)}
    (ha : A.card ≤ 2 ^ allowance n) (hk : Fintype.card (K → K) ≤ 2 ^ allowance n) :
    ∃ (seed : Bits n) (q : FourChoices.Quad (Bits n)),
      ∀ (u : Base (Fin n) K) (z : Lists (Fin n)), u.seed.1 = seed → fixed z = q →
        u.data.1 ∈ A → Accepts R e addr τ code u z →
          2 ^ 20 * errors e u z ≤ Fintype.card K := by
  have hd : 2 ≤ 2 ^ allowance n := Nat.le_self_pow (by unfold allowance; omega) _
  have hn : Fintype.card (Cube (Fin n)) = 2 ^ n := by simp [Cube]
  obtain ⟨seed, hs⟩ := choose_anchor (S := R) (by omega : 1 ≤ 2 ^ allowance n)
    (by rwa [hn]) ha
  have hcand := candidate_bound hd hk hs
  have hh (u : Base (Fin n) K) (i : Fin 4) :
      (2 ^ allowance n) ^ 10 * (forbidden R e addr τ code u i).card <
        Fintype.card (Cube (Fin n)) ^ 3 := by
    rw [hn]
    exact forbidden_small rounds he hr hc ht lo hi e addr u i
  obtain ⟨q, hq⟩ := FourChoices.avoid hd _ hcand (forbidden R e addr τ code) (fun u _ ↦ hh u)
  refine ⟨seed, q, ?_⟩
  rintro u z h₁ rfl hu h
  exact h.bound (hq u (candidates_mem u h₁ hu h.seed h.data))

end Bounds

end SuperlinearMcsp.Records
